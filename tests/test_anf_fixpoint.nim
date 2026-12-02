## Trigger-2 fixpoint check: generic ANF clients and the four bench shapes.
## The compiler demo is intentionally measured separately because its Block IR
## is private to test_compiler.nim and uses blockAnf/fromBlockAnf.

import staging/anf

type
  Kind = enum litK, inputK, refK, addK, mulK, loopK, effectK, readK, divergeK
  Expr = ref object
    kind: Kind
    value: int
    name: string
    left, right: Expr

proc lit(v: int): Expr = Expr(kind: litK, value: v)
proc input(n: string): Expr = Expr(kind: inputK, name: n)
proc refE(n: string): Expr = Expr(kind: refK, name: n)
proc add(a, b: Expr): Expr = Expr(kind: addK, left: a, right: b)
proc mul(a, b: Expr): Expr = Expr(kind: mulK, left: a, right: b)
proc loop(a: Expr): Expr = Expr(kind: loopK, left: a)
proc effect(): Expr = Expr(kind: effectK)
proc readVar(): Expr = Expr(kind: readK)
proc diverge(): Expr = Expr(kind: divergeK)

proc children(e: Expr): seq[Expr] =
  case e.kind
  of addK, mulK: @[e.left, e.right]
  of loopK: @[e.left]
  else: @[]

proc rebuild(e: Expr; kids: seq[Expr]): Expr =
  case e.kind
  of addK: add(kids[0], kids[1])
  of mulK: mul(kids[0], kids[1])
  of loopK: loop(kids[0])
  else: e

proc key(e: Expr): string =
  case e.kind
  of litK: "lit(" & $e.value & ")"
  of inputK: "in(" & e.name & ")"
  of refK: "ref(" & e.name & ")"
  of addK: "add(" & key(e.left) & "," & key(e.right) & ")"
  of mulK: "mul(" & key(e.left) & "," & key(e.right) & ")"
  of loopK: "loop(" & key(e.left) & ")"
  of effectK: "effect"
  of readK: "read"
  of divergeK: "diverge"

proc refs(e: Expr): string =
  if e.kind == refK: return e.name
  for c in children(e): result.add(refs(c))

let cb = AnfCallbacks[Expr](
  children: children, rebuild: rebuild, key: key,
  isAtomic: proc(e: Expr): bool = e.kind in {litK, inputK, refK},
  refName: proc(e: Expr): string = (if e.kind == refK: e.name else: ""),
  makeRef: refE,
  isBoundary: proc(e: Expr): bool = e.kind == loopK,
  binders: proc(e: Expr): seq[string] = @[],
  freeVars: proc(e: Expr): seq[string] = (if e.kind == refK: @[e.name] else: @[]),
  isPure: proc(e: Expr): bool = e.kind notin {effectK, readK},
  isTotal: proc(e: Expr): bool = e.kind != divergeK)

proc pipeline(e: Expr): Expr =
  fromAnf(dceAnf(licmAnf(cseAnf(toAnf(e, cb), cb), cb), cb), cb)

proc residual(e: Expr): string = key(e)

proc check(name: string; e: Expr) =
  let one = pipeline(e)
  let two = pipeline(one)
  doAssert residual(one) == residual(two), name & " changed on iteration 2"
  let three = pipeline(two)
  doAssert residual(two) == residual(three), name & " did not converge"
  echo name, " identical"

proc chain(n: int): Expr =
  result = input("x")
  for _ in 1 .. n: result = add(result, lit(1))

proc balanced(n: int; lo = 0): Expr =
  if n == 1: return input("v" & $lo)
  let h = n div 2
  add(balanced(h, lo), balanced(n - h, lo + h))

proc loopChain(n: int): Expr =
  result = refE("i")
  for _ in 1 .. n: result = add(result, lit(1))
  result = loop(result)

proc loopHoist(n: int): Expr =
  var c = refE("i")
  for _ in 1 .. n: c = add(c, lit(1))
  let inv = mul(input("a"), lit(7))
  loop(add(add(c, inv), inv))

when isMainModule:
  check("loop", loop(add(input("a"), input("b"))))
  check("nested-region", add(loop(add(input("a"), input("b"))), input("c")))
  check("effect", add(effect(), lit(1)))
  check("effect-loop", loop(add(effect(), lit(1))))
  check("read", loop(add(readVar(), input("a"))))
  check("non-total", loop(diverge()))
  check("licm", loop(add(mul(input("n"), lit(2)), input("a"))))
  check("chain-N1000", chain(1000))
  check("balanced-N1000", balanced(1024))
  check("loop-N1000", loopChain(1000))
  check("loop-hoist-N1000", loopHoist(1000))
  echo "ok: ANF trigger-2 fixpoint"
