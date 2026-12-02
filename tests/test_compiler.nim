## Small staged expression-language compiler demo.
##
## The object language is tagless-final, while the staged interpreter uses the
## framework only for binding-time decisions.  Its residual Block IR is local
## to this demo, deliberately keeping the framework's IRNode opaque.

import staging/framework
import staging/anf
import std/[os, osproc, sequtils, strutils, times]

type
  Base[I, B] = object
    lit: proc(x: int): I
    boolLit: proc(x: bool): B

  Arith[I, B] = object
    add: proc(x, y: I): I
    mul: proc(x, y: I): I
    greater: proc(x, y: I): B

  IfThenElse[I, B] = object
    ifThen: proc(c: B, yes, no: proc(): I): I

  ArithSym[I, B] = object
    base: Base[I, B]
    arith: Arith[I, B]
    ite: IfThenElse[I, B]
    variable: proc(name: string): I

  Exp = ref object of RootObj
  ConstExp = ref object of Exp
    value: int
  BoolConstExp = ref object of Exp
    value: bool
  InputExp = ref object of Exp
    name: string
  Sym = ref object of Exp
    id: int
  UnitExp = ref object of Exp

  DefKind = enum dkAdd, dkMul, dkGreater, dkIf, dkDecl, dkRead, dkWrite,
    dkSeq, dkWhile
  Block = object
    stms: seq[Stm]
    result: Exp
  Def = ref object of Exp
    kind: DefKind
    left, right: Exp
    cond: Exp
    init, value, varExp: Exp
    body: Block
    first, second: Exp
    thenBlock, elseBlock: Block
  Stm = object
    sym: Sym
    rhs: Def
  Residual = ref object of IRNode
    exp: Exp

  ReifyContext = ref object
    nextId: int
    blocks: seq[Block]

proc constExp(x: int): Exp = ConstExp(value: x)
proc boolConstExp(x: bool): Exp = BoolConstExp(value: x)
proc inputExp(name: string): Exp = InputExp(name: name)
proc unitExp(): Exp = UnitExp()

proc repExp[T](r: Rep[T]): Exp =
  if r.isStatic:
    when T is int:
      return constExp(r.staticVal)
    elif T is bool:
      return boolConstExp(r.staticVal)
  Residual(r.node).exp

proc reflectDef(ctx: ReifyContext, d: Def): Sym =
  let s = Sym(id: ctx.nextId)
  inc ctx.nextId
  ctx.blocks[^1].stms.add(Stm(sym: s, rhs: d))
  s

proc reifyBlock(ctx: ReifyContext, body: proc(): Rep[int]): Block =
  ctx.blocks.add(Block(stms: @[]))
  let value = body()
  ctx.blocks[^1].result = repExp(value)
  ctx.blocks.pop()

proc repFromExp(e: Exp): Rep[int] =
  if e of ConstExp: return liftNow(ConstExp(e).value)
  dynamic[int](Residual(exp: e))

proc repUnitFromExp(e: Exp): Rep[Unit] =
  if e of UnitExp: return unit()
  dynamic[Unit](Residual(exp: e))

proc residual(ctx: ReifyContext, d: Def): Rep[int] =
  dynamic[int](Residual(exp: reflectDef(ctx, d)))

proc residualBool(ctx: ReifyContext, d: Def): Rep[bool] =
  dynamic[bool](Residual(exp: reflectDef(ctx, d)))

proc addStaged(ctx: ReifyContext, a, b: Rep[int]): Rep[int] =
  if a.isStatic and a.staticVal == 0: return b
  if b.isStatic and b.staticVal == 0: return a
  smartOp[int](a, b,
    proc(x, y: int): int = x + y,
    proc(x, y: Rep[int]): IRNode =
      Residual(exp: reflectDef(ctx, Def(kind: dkAdd, left: repExp(x), right: repExp(y)))))

proc mulStaged(ctx: ReifyContext, a, b: Rep[int]): Rep[int] =
  if a.isStatic and a.staticVal == 0: return liftNow(0)
  if b.isStatic and b.staticVal == 0: return liftNow(0)
  if a.isStatic and a.staticVal == 1: return b
  if b.isStatic and b.staticVal == 1: return a
  smartOp[int](a, b,
    proc(x, y: int): int = x * y,
    proc(x, y: Rep[int]): IRNode =
      Residual(exp: reflectDef(ctx, Def(kind: dkMul, left: repExp(x), right: repExp(y)))))

proc greaterStaged(ctx: ReifyContext, a, b: Rep[int]): Rep[bool] =
  if a.isStatic and b.isStatic: return liftNow(a.staticVal > b.staticVal)
  residualBool(ctx, Def(kind: dkGreater, left: repExp(a), right: repExp(b)))

proc ifStaged(ctx: ReifyContext, c: Rep[bool], yes, no: proc(): Rep[int]): Rep[int] =
  var thenBlock, elseBlock: Block
  let stagedYes = proc(): Rep[int] =
    thenBlock = reifyBlock(ctx, yes)
    repFromExp(thenBlock.result)
  let stagedNo = proc(): Rep[int] =
    elseBlock = reifyBlock(ctx, no)
    repFromExp(elseBlock.result)
  smartIf[int](c, stagedYes, stagedNo,
    proc(cond: Rep[bool], thenValue, elseValue: Rep[int]): IRNode =
      Residual(exp: reflectDef(ctx, Def(kind: dkIf, cond: repExp(cond),
        thenBlock: thenBlock, elseBlock: elseBlock))))

proc stagedSym(ctx: ReifyContext): ArithSym[Rep[int], Rep[bool]] =
  ArithSym[Rep[int], Rep[bool]](
    base: Base[Rep[int], Rep[bool]](
      lit: proc(x: int): Rep[int] = liftNow(x),
      boolLit: proc(x: bool): Rep[bool] = liftNow(x)),
    arith: Arith[Rep[int], Rep[bool]](
      add: proc(x, y: Rep[int]): Rep[int] = addStaged(ctx, x, y),
      mul: proc(x, y: Rep[int]): Rep[int] = mulStaged(ctx, x, y),
      greater: proc(x, y: Rep[int]): Rep[bool] = greaterStaged(ctx, x, y)),
    ite: IfThenElse[Rep[int], Rep[bool]](
      ifThen: proc(c: Rep[bool], yes, no: proc(): Rep[int]): Rep[int] =
        ifStaged(ctx, c, yes, no)),
    variable: proc(name: string): Rep[int] = dynamic[int](Residual(exp: inputExp(name))))

type
  LoopSym[I, B, S, C] = object
    unit: proc(): S
    whileLoop: proc(cond: proc(): B, body: proc(): S): S
    varNew: proc(init: I): C
    readVar: proc(v: C): I
    writeVar: proc(v: C, value: I): S
    seq: proc(a, b: S): S

proc directLoopSym(): LoopSym[int, bool, Unit, ref int] =
  LoopSym[int, bool, Unit, ref int](
    unit: proc(): Unit = Unit(),
    whileLoop: proc(c: proc(): bool, body: proc(): Unit): Unit =
      (while c(): discard body(); Unit()),
    varNew: proc(init: int): ref int = (var r: ref int; new(r); r[] = init; r),
    readVar: proc(v: ref int): int = v[],
    writeVar: proc(v: ref int, value: int): Unit = (v[] = value; Unit()),
    seq: proc(a, b: Unit): Unit = Unit())

proc inlineCondExp(ctx: ReifyContext; e: Exp): Exp =
  ## Expand a residual reference to the pure expression tree it names, so a
  ## `while` condition is re-evaluated every iteration instead of reading a
  ## `let` computed once before the loop. `reflectDef` names every composite,
  ## so the staged condition arrives as a Sym for a binding in the enclosing
  ## block; emitting `while <that sym>:` would loop forever on its first
  ## value. Only pure value kinds are inlined: a `dkDecl` Sym stays a
  ## reference to the variable, and statement kinds are never a condition.
  if e of Sym:
    for stm in ctx.blocks[^1].stms:
      if stm.sym.id == Sym(e).id and
          stm.rhs.kind in {dkAdd, dkMul, dkGreater, dkRead}:
        return inlineCondExp(ctx, stm.rhs)
    return e
  if e of Def:
    let d = Def(e)
    case d.kind
    of dkAdd, dkMul, dkGreater:
      return Def(kind: d.kind, left: inlineCondExp(ctx, d.left),
        right: inlineCondExp(ctx, d.right))
    of dkRead:
      return Def(kind: dkRead, varExp: d.varExp)
    else: return e
  e

proc stagedLoopSym(ctx: ReifyContext): LoopSym[Rep[int], Rep[bool], Rep[Unit], Var[int]] =
  LoopSym[Rep[int], Rep[bool], Rep[Unit], Var[int]](
    unit: proc(): Rep[Unit] = unit(),
    whileLoop: proc(c: proc(): Rep[bool], body: proc(): Rep[Unit]): Rep[Unit] =
      (var bodyBlock: Block;
       smartWhile(c,
         proc(): Rep[Unit] =
           (bodyBlock = reifyBlock(ctx, proc(): Rep[int] =
              (discard body(); liftNow(0))); bodyBlock.result = unitExp(); unit()),
         proc(c: Rep[bool], b: Rep[Unit]): IRNode =
           Residual(exp: reflectDef(ctx, Def(kind: dkWhile,
             cond: inlineCondExp(ctx, repExp(c)), body: bodyBlock))))),
    varNew: proc(init: Rep[int]): Var[int] =
      (let s = reflectDef(ctx, Def(kind: dkDecl, init: repExp(init))); Var[int](node: Residual(exp: s))),
    readVar: proc(v: Var[int]): Rep[int] =
      residual(ctx, Def(kind: dkRead, varExp: Residual(v.node).exp)),
    writeVar: proc(v: Var[int], value: Rep[int]): Rep[Unit] =
      repUnitFromExp(reflectDef(ctx, Def(kind: dkWrite,
        varExp: Residual(v.node).exp, value: repExp(value)))),
    seq: proc(a, b: Rep[Unit]): Rep[Unit] =
      repUnitFromExp(reflectDef(ctx, Def(kind: dkSeq, first: repExp(a), second: repExp(b)))))

proc loopDemo[I, B, S, C](a: ArithSym[I, B]; l: LoopSym[I, B, S, C]): I =
  let i = l.varNew(a.base.lit(0))
  let acc = l.varNew(a.base.lit(0))
  let body = l.whileLoop(
    proc(): B = a.arith.greater(a.base.lit(3), l.readVar(i)),
    proc(): S =
      let invariant = a.arith.add(a.variable("x"), a.base.lit(1))
      let dead = a.arith.add(a.variable("x"), a.base.lit(7))
      discard dead
      l.seq(
        l.writeVar(acc, a.arith.add(l.readVar(acc), invariant)),
        l.writeVar(i, a.arith.add(l.readVar(i), a.base.lit(1)))))
  discard body
  l.readVar(acc)

proc directSym(x: int): ArithSym[int, bool] =
  ArithSym[int, bool](
    base: Base[int, bool](lit: proc(n: int): int = n,
                          boolLit: proc(b: bool): bool = b),
    arith: Arith[int, bool](add: proc(a, b: int): int = a + b,
                            mul: proc(a, b: int): int = a * b,
                            greater: proc(a, b: int): bool = a > b),
    ite: IfThenElse[int, bool](ifThen: proc(c: bool, yes, no: proc(): int): int =
      if c: yes() else: no()),
    variable: proc(name: string): int =
      if name == "x": x else: raise newException(ValueError, "unbound: " & name))

proc sample[S, B](s: ArithSym[S, B]): S =
  ## x > 2 ? ((x * 2) + 1) : ((x + 0) + (2 * 3))
  s.ite.ifThen(s.arith.greater(s.variable("x"), s.base.lit(2)),
    proc(): S = s.arith.add(s.arith.mul(s.variable("x"), s.base.lit(2)), s.base.lit(1)),
    proc(): S = s.arith.add(s.arith.add(s.variable("x"), s.base.lit(0)),
                             s.arith.mul(s.base.lit(2), s.base.lit(3))))

proc literal[S, B](s: ArithSym[S, B]): S = s.base.lit(7)

proc nested[S, B](s: ArithSym[S, B]): S =
  s.arith.add(s.arith.mul(s.base.lit(2), s.base.lit(3)),
              s.arith.add(s.base.lit(4), s.base.lit(5)))

proc staticConditional[S, B](s: ArithSym[S, B]): S =
  s.ite.ifThen(s.base.boolLit(true),
    proc(): S = s.base.lit(8),
    proc(): S = s.base.lit(99))

proc emitExp(e: Exp): string
proc emitDef(d: Def): string
proc emitBlock(b: Block): string =
  result = "(block:\n"
  for stm in b.stms:
    if stm.rhs.kind == dkDecl:
      result.add("  var s" & $stm.sym.id & " = " & emitExp(stm.rhs.init) & "\n")
    elif stm.rhs.kind in {dkWrite, dkWhile, dkSeq}:
      result.add("  " & emitDef(stm.rhs) & "\n")
    else:
      result.add("  let s" & $stm.sym.id & " = " & emitDef(stm.rhs) & "\n")
  result.add("  " & emitExp(b.result) & "\n)")

proc emitExp(e: Exp): string =
  if e of ConstExp: return $ConstExp(e).value
  if e of BoolConstExp: return if BoolConstExp(e).value: "true" else: "false"
  if e of InputExp: return InputExp(e).name
  if e of Sym: return "s" & $Sym(e).id
  if e of UnitExp: return "discard"
  if e of Def: return emitDef(Def(e))
  raise newException(ValueError, "unexpected non-atomic expression")

proc emitDef(d: Def): string =
  case d.kind
  of dkAdd: "(" & emitExp(d.left) & " + " & emitExp(d.right) & ")"
  of dkMul: "(" & emitExp(d.left) & " * " & emitExp(d.right) & ")"
  of dkGreater: "(" & emitExp(d.left) & " > " & emitExp(d.right) & ")"
  of dkIf: "(if " & emitExp(d.cond) & ": " & emitBlock(d.thenBlock) &
           " else: " & emitBlock(d.elseBlock) & ")"
  of dkDecl: emitExp(d.init)
  of dkRead: emitExp(d.varExp)
  of dkWrite: emitExp(d.varExp) & " = " & emitExp(d.value)
  of dkSeq: "discard"
  of dkWhile:
    "while " & emitExp(d.cond) & ":\n  " & emitBlock(d.body).replace("\n", "\n  ")

proc emitProgram(b: Block, x: int): string =
  "let x = " & $x & "\nlet answer = " & emitBlock(b) & "\necho answer\n"

proc runEmitted(b: Block, x: int): int =
  let stamp = $int(epochTime())
  let source = getTempDir() / ("staging_compiler_" & stamp & ".nim")
  writeFile(source, emitProgram(b, x))
  let (output, code) = execCmdEx("export PATH=\"$HOME/.nimble/bin:$PATH\"; nim c -r --nimcache:/tmp/nimcache-emitted-compiler92 --hints:off " & quoteShell(source))
  removeFile(source)
  doAssert code == 0, output & "\nSOURCE:\n" & emitProgram(b, x)
  parseInt(output.strip().splitLines()[^1])

type BlockExp = ref object of Exp
  blk: Block

proc anfChildren(e: Exp): seq[Exp] =
  if e of Def:
    let d = Def(e)
    case d.kind
    of dkAdd, dkMul, dkGreater: @[d.left, d.right]
    of dkIf: @[d.cond, BlockExp(blk: d.thenBlock), BlockExp(blk: d.elseBlock)]
    of dkDecl: @[d.init]
    of dkRead: @[d.varExp] # Exposed for liveness, excluded by freeVars below.
    of dkWrite: @[d.varExp, d.value]
    of dkSeq: @[d.first, d.second]
    of dkWhile: @[d.cond]
  else: @[]

proc anfRebuild(e: Exp; kids: seq[Exp]): Exp =
  if e of BlockExp: return BlockExp(blk: BlockExp(e).blk)
  if not (e of Def): return e
  let d = Def(e)
  case d.kind
  of dkAdd, dkMul, dkGreater:
    Def(kind: d.kind, left: kids[0], right: kids[1])
  of dkDecl: Def(kind: dkDecl, init: kids[0])
  of dkRead: d
  of dkWrite: Def(kind: dkWrite, varExp: d.varExp, value: kids[1])
  of dkSeq: Def(kind: dkSeq, first: kids[0], second: kids[1])
  of dkWhile: Def(kind: dkWhile, cond: kids[0], body: d.body)
  else: d

proc blockFreeVars(b: Block): seq[string]

proc anfFreeVars(e: Exp): seq[string] =
  ## Names the right-hand side depends on, for LICM's region-local check.
  ## Sym references and inputs are free vars; a Var read is NOT one — the
  ## region may change the cell, so listing it would let LICM hoist a
  ## computation across a mutation (see the soundness notes in anf.nim).
  if e of Sym: @[$Sym(e).id]
  elif e of InputExp: @[InputExp(e).name]
  elif e of Def:
    let d = Def(e)
    case d.kind
    of dkAdd, dkMul, dkGreater: anfFreeVars(d.left) & anfFreeVars(d.right)
    of dkIf: anfFreeVars(d.cond) & blockFreeVars(d.thenBlock) &
      blockFreeVars(d.elseBlock)
    of dkDecl: anfFreeVars(d.init)
    of dkRead: @[] # the cell's value is region-mutable, not a free var
    of dkWrite: anfFreeVars(d.value) # the target cell is not a value dep
    of dkSeq: anfFreeVars(d.first) & anfFreeVars(d.second)
    of dkWhile: anfFreeVars(d.cond) # the body is a separate region
  else: @[]

proc blockFreeVars(b: Block): seq[string] =
  for stm in b.stms: result.add(anfFreeVars(stm.rhs))
  result.add(anfFreeVars(b.result))

proc anfCallbacks(): AnfCallbacks[Exp] =
  AnfCallbacks[Exp](
    children: anfChildren, rebuild: anfRebuild,
    key: proc(e: Exp): string =
      if e of Def: emitDef(Def(e))
      elif e of ConstExp: "c" & $ConstExp(e).value
      elif e of BoolConstExp: "b" & $BoolConstExp(e).value
      elif e of InputExp: "i" & InputExp(e).name
      elif e of Sym: "s" & $Sym(e).id
      else: "unit",
    isAtomic: proc(e: Exp): bool = e of ConstExp or e of BoolConstExp or
      e of InputExp or e of Sym or e of UnitExp,
    refName: proc(e: Exp): string =
      (if e of Sym: $Sym(e).id else: ""),
    makeRef: proc(name: string): Exp = Sym(id: parseInt(name)),
    isBoundary: proc(e: Exp): bool = e of Def and Def(e).kind == dkWhile,
    binders: proc(e: Exp): seq[string] = @[],
    freeVars: anfFreeVars,
    isPure: proc(e: Exp): bool = not (e of Def and Def(e).kind in {dkDecl, dkWrite, dkRead, dkWhile, dkSeq}),
    isTotal: proc(e: Exp): bool = true)

proc blockAnf(b: Block; cb: AnfCallbacks[Exp]): AnfProg[Exp] =
  result = AnfProg[Exp](stmts: @[], result: b.result)
  for stm in b.stms:
    var binding = AnfBinding[Exp](name: $stm.sym.id, rhs: stm.rhs)
    if stm.rhs.kind == dkWhile:
      binding.nested = @[blockAnf(stm.rhs.body, cb)]
    result.stmts.add(binding)

proc fromBlockAnf(p: AnfProg[Exp]; cb: AnfCallbacks[Exp]): Block =
  result = Block(stms: @[], result: p.result)
  for binding in p.stmts:
    let rhs = Def(binding.rhs)
    var stm = Stm(sym: Sym(id: parseInt(binding.name)), rhs: rhs)
    if rhs.kind == dkWhile and binding.nested.len == 1:
      stm.rhs.body = fromBlockAnf(binding.nested[0], cb)
    result.stms.add(stm)

proc runAnfPipeline(b: Block): Block =
  let cb = anfCallbacks()
  # The Block adapter is the toAnf/fromAnf boundary for this IR: the residual
  # is already ANF by construction (reflectDef names every composite), so
  # blockAnf/fromBlockAnf perform the conversion, and the framework's
  # toAnf/fromAnf round-trip is covered by tests/test_anf.nim. The framework
  # pair is not called here: it cannot rebuild nested Block fields from
  # references, so it would mis-rebuild the while body as its condition.
  let initial = blockAnf(b, cb)
  doAssert checkAnf(initial, cb).len == 0
  let piped = dceAnf(licmAnf(cseAnf(initial, cb), cb), cb)
  doAssert checkAnf(piped, cb).len == 0
  fromBlockAnf(piped, cb)

when isMainModule:
  let d = directSym(5)
  doAssert literal(d) == 7
  doAssert nested(d) == 15
  doAssert staticConditional(d) == 8
  doAssert sample(d) == 11
  let ctx = ReifyContext(nextId: 0, blocks: @[])
  let staged = stagedSym(ctx)
  let topBlock = reifyBlock(ctx, proc(): Rep[int] = sample(staged))
  doAssert topBlock.stms.len == 2
  doAssert topBlock.stms[1].rhs.kind == dkIf
  doAssert topBlock.stms[1].rhs.thenBlock.stms.len == 2
  doAssert topBlock.stms[1].rhs.elseBlock.stms.len == 1
  doAssert topBlock.stms[1].rhs.elseBlock.stms[0].rhs.kind == dkAdd
  doAssert topBlock.stms[1].rhs.elseBlock.stms[0].rhs.right of ConstExp
  doAssert runEmitted(topBlock, 5) == sample(d)

  let directLoop = loopDemo(directSym(5), directLoopSym())
  let loopCtx = ReifyContext(nextId: 0, blocks: @[])
  let loopResidual = reifyBlock(loopCtx, proc(): Rep[int] =
    loopDemo(stagedSym(loopCtx), stagedLoopSym(loopCtx)))
  doAssert directLoop == 18
  let productionCb = anfCallbacks()
  let productionInitial = blockAnf(loopResidual, productionCb)
  doAssert checkAnf(productionInitial, productionCb).len == 0
  var brokenFree = productionCb
  brokenFree.freeVars = proc(e: Exp): seq[string] = @[]
  doAssert checkAnf(productionInitial, brokenFree).
    anyIt(it.startsWith("freeVars:"))
  var brokenWrite = productionCb
  brokenWrite.rebuild = proc(e: Exp; kids: seq[Exp]): Exp =
    if e of Def and Def(e).kind == dkWrite:
      Def(kind: dkWrite, varExp: Def(e).varExp, value: kids[0])
    else: anfRebuild(e, kids)
  doAssert checkAnf(productionInitial, brokenWrite).
    anyIt(it.startsWith("rebuild:"))
  let optimized = runAnfPipeline(loopResidual)
  var loop: Def = nil
  var loopIdx = -1
  var hoistedIdx = -1
  for idx, stm in optimized.stms:
    if stm.rhs.kind == dkWhile: loopIdx = idx; loop = stm.rhs
    # The loop-invariant x+1 binding, hoisted out of the loop by LICM.
    if stm.rhs.kind == dkAdd and stm.rhs.left of InputExp and
        InputExp(stm.rhs.left).name == "x" and stm.rhs.right of ConstExp and
        ConstExp(stm.rhs.right).value == 1:
      hoistedIdx = idx
  doAssert not loop.isNil
  doAssert hoistedIdx >= 0 and loopIdx >= 0 and hoistedIdx < loopIdx
  # DCE: no x+7 binding remains anywhere in the optimized residual.
  proc hasDeadAdd(b: Block): bool =
    for stm in b.stms:
      if stm.rhs.kind == dkAdd and stm.rhs.right of ConstExp and
          ConstExp(stm.rhs.right).value == 7:
        return true
      if stm.rhs.kind == dkWhile and hasDeadAdd(stm.rhs.body): return true
      if stm.rhs.kind == dkIf and
          (hasDeadAdd(stm.rhs.thenBlock) or hasDeadAdd(stm.rhs.elseBlock)):
        return true
    false
  doAssert not hasDeadAdd(optimized)
  # The loop still does its work: the two writes survive (the value adds
  # that feed them stay in the body; only the invariant left it).
  var writes = 0
  for stm in loop.body.stms:
    if stm.rhs.kind == dkWrite: inc writes
  doAssert writes == 2
  doAssert runEmitted(optimized, 5) == directLoop

  let matrixCtx = ReifyContext(nextId: 0, blocks: @[])
  let matrixSym = stagedSym(matrixCtx)
  let matrixBlock = reifyBlock(matrixCtx, proc(): Rep[int] = nested(matrixSym))
  doAssert matrixBlock.stms.len == 0
  doAssert ConstExp(matrixBlock.result).value == nested(d)
  let branchBlock = reifyBlock(matrixCtx, proc(): Rep[int] = staticConditional(matrixSym))
  doAssert branchBlock.stms.len == 0
  doAssert ConstExp(branchBlock.result).value == staticConditional(d)

  let staticCtx = ReifyContext(nextId: 0, blocks: @[])
  let staticSym = stagedSym(staticCtx)
  let staticBlock = reifyBlock(staticCtx, proc(): Rep[int] =
    staticSym.arith.add(staticSym.base.lit(2), staticSym.base.lit(3)))
  doAssert staticBlock.stms.len == 0
  doAssert ConstExp(staticBlock.result).value == 5
  echo "ok: direct/staged compiler, Block reification, local folding, and emitter"
