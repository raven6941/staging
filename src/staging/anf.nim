## Tree-to-ANF conversion and ANF rewrites.
##
## Decision: ANF is a separate, generic pass over the residual tree, NOT
## Def nodes in the residual and NOT a new IR with its own traversal.
##
## - Def nodes in the residual are rejected: the residual is DSL-owned
##   (the framework never inspects IRNode), so forcing a Def/Exp split on
##   every DSL would be invasive and would break the library's
##   codegen-agnostic stance. ANF as a pass leaves the residual tree
##   untouched; DSLs opt in per pass.
## - ANF with its own traversal is rejected as unnecessary: the flat
##   binding list makes traversal a linear scan, and the existing generic
##   `mapTree`/`substTree` already cover tree passes. Rewrites over ANF
##   are plain scans over bindings plus a substitution table.
##
## Mechanism: `toAnf` names every composite subexpression (post-order,
## fresh name per composite node) so each binding's right-hand side has
## only atomic children — literals, inputs, and references. That is the
## whole normal form, and it is where rewrites belong: an
## `ArithExpOpt`-style rule sees `x + 0` directly instead of hunting it
## inside a nested tree, and CSE is a keyed dedup of the flat binding
## list. `fromAnf` expands each binding once, in order, so the
## result is again an ordinary residual tree and genlet/codegen keep
## working unchanged. `dceAnf` drops bindings nothing references — one
## backward walk, since a binding only mentions earlier bindings.
##
## Regions: when `isBoundary` is supplied, each boundary node's children
## normalize into nested regions attached to the binding (`nested` on
## `AnfBinding`), so a binding named inside a loop/fun body never appears
## in the enclosing list. `cseAnf`/`dceAnf`/`optAnf` run per region; a
## duplicate is never merged across a boundary when it mentions a binder.
## With no boundary callback the behaviour is exactly the old flat list.
##
## Soundness notes for clients:
## - `key` must distinguish nodes structurally, including child reference
##   names; two bindings with equal keys are the same computation.
## - Effect discipline: with `isPure` supplied, an effectful binding is
##   a root — never merged by `cseAnf`, never dropped by `dceAnf` — and a
##   binding whose right-hand side transitively contains an effect is
##   likewise a root; `optAnf` never applies a rule to a binding whose
##   nested region contains an effect. When `isTotal` is supplied, a
##   pure-but-non-total binding is also a DCE root and a nested non-total
##   binding blocks the corresponding `optAnf` rewrite. Nil `isTotal` is the
##   lenient pure-only default and is a client obligation, like `key` and
##   `isPure`. Without `isPure` the old client
##   obligation stands: an effectful nullary node (a `read()` with no
##   children) must get a distinct key per occurrence, or the client must
##   keep it out of CSE; otherwise two reads would collapse into one.
##   `isAtomic` lets the client force such a node to be bound (never
##   inlined as an atom) even though it has no children.
## - For LICM, `freeVars` must exclude any name whose value the region may
##   change (Var reads, mutable cells). Listing Var reads in `freeVars` gives
##   unsound motion; this is a client obligation like `key` / `isPure`.
## - A rewrite rule must return an atom (literal, input, or reference)
##   or its input unchanged; returning a composite node is a client bug
##   and is asserted against.
## - `checkAnf` is an opt-in callback-consistency checker. It checks rebuild
##   round-trips, direct-child free-variable coverage, root-local purity and
##   totality attestations, lexical dangling references, and ANF shape. It
##   returns tagged violations rather than raising. Free-variable coverage is
##   scoped to what LICM's region-local guard consults (same-list bindings
##   and enclosing binders): references to enclosing-list bindings need not
##   be listed, which is what keeps the Var-read exclusion checkable (a cell
##   identity names an enclosing dkDecl binding). The checks are limited by
##   the callbacks: rebuild is only as discriminating as `key` (the demo's
##   `dkSeq` key is intentionally "discard"), and the demo adapter does not
##   flatten `dkIf` blocks, so such bindings are not expected to pass ANF-form
##   checking. It also cannot mechanically check `read()`'s distinct-key
##   obligation without `isPure`.

import std/[algorithm, tables]

type
  AnfCallbacks*[T] = object
    children*: proc(node: T): seq[T]
    rebuild*: proc(node: T; children: seq[T]): T
    key*: proc(node: T): string
    isAtomic*: proc(node: T): bool
    refName*: proc(node: T): string
    makeRef*: proc(name: string): T
    isBoundary*: proc(node: T): bool
    binders*: proc(node: T): seq[string]
    freeVars*: proc(node: T): seq[string]
    isPure*: proc(node: T): bool
    isTotal*: proc(node: T): bool

  AnfProg*[T] = object
    stmts*: seq[AnfBinding[T]]
    result*: T

  AnfBinding*[T] = object
    name*: string
    rhs*: T
    ## One nested region per child of a boundary RHS.  The corresponding
    ## child in rhs is the result of that region.  Keeping this metadata on
    ## the binding avoids introducing a second client IR while making region
    ## boundaries explicit to all ANF passes.
    nested*: seq[AnfProg[T]]

proc checkAnf*[T](prog: AnfProg[T]; cb: AnfCallbacks[T];
                  freeNames: openArray[string] = []): seq[string] =
  ## Validate the obligations documented above without changing the program.
  var violations: seq[string] = @[]
  var free = initTable[string, bool]()
  for name in freeNames: free[name] = true

  proc add(tag, name, detail: string) =
    violations.add(tag & name & " " & detail)

  proc walkRebuild(node: T; name: string) =
    var kids: seq[T] = @[]
    for child in cb.children(node):
      walkRebuild(child, name)
      kids.add(child)
    # This deliberately trusts key for structural discrimination.
    if cb.key(cb.rebuild(node, kids)) != cb.key(node):
      add("rebuild:", name, "key changed after rebuilding")

  proc directRefs(node: T): seq[string] =
    for child in cb.children(node):
      let refName = cb.refName(child)
      if refName.len > 0: result.add(refName)

  proc checkPurity(node: T; name: string) =
    if not cb.isPure.isNil and cb.isPure(node):
      for child in cb.children(node):
        if not cb.isPure(child):
          add("purity:", name, "pure root has impure direct child")
  proc checkTotality(node: T; name: string) =
    if not cb.isTotal.isNil and cb.isTotal(node):
      for child in cb.children(node):
        if not cb.isTotal(child):
          add("totality:", name, "total root has non-total direct child")

  proc checkAnfNode(node: T; name: string; boundary: bool) =
    if not boundary:
      for child in cb.children(node):
        if not cb.isAtomic(child):
          add("anfForm:", name, "non-atomic direct child")

  proc checkFree(node: T; name: string; sameList, binders: Table[string, bool]) =
    ## LICM's region-local guard consults freeVars only for names bound in
    ## the same list or bound by an enclosing boundary: a reference to an
    ## enclosing-list binding stays valid when the binding is hoisted (the
    ## enclosing binding is immutable and defined before the boundary), so
    ## freeVars need not list it. This is also what makes the documented
    ## Var-read exclusion checkable: a cell identity (a dkRead/dkWrite
    ## varExp) names an enclosing dkDecl binding, and requiring it in
    ## freeVars would contradict the exclusion.
    ## Only bindings LICM could move are checked: an impure or non-total
    ## binding never moves, so its freeVars is never consulted. In
    ## particular a same-list dkRead's varExp names its own list's dkDecl
    ## cell binding — requiring that name in freeVars would again
    ## contradict the exclusion. Nil isPure/isTotal is treated as
    ## movable (strict): the client has not attested otherwise.
    if cb.freeVars.isNil: return
    if not cb.isPure.isNil and not cb.isPure(node): return
    if not cb.isTotal.isNil and not cb.isTotal(node): return
    var vars = initTable[string, bool]()
    for refName in directRefs(node):
      if refName in sameList or refName in binders: vars[refName] = true
    for refName in vars.keys:
      var found = false
      for supplied in cb.freeVars(node):
        if supplied == refName: found = true
      if not found: add("freeVars:", name, "missing " & refName)

  proc checkDanglingNode(node: T; name: string; visible: Table[string, bool]) =
    let refName = cb.refName(node)
    if refName.len > 0 and refName notin visible and refName notin free:
      add("dangling:", name, "unresolved " & refName)
    for child in cb.children(node): checkDanglingNode(child, name, visible)

  proc checkRegion(p: AnfProg[T]; inherited: Table[string, bool];
                   regionName: string; binders: Table[string, bool]) =
    var all = inherited
    var ownNames = initTable[string, bool]()
    for stmt in p.stmts:
      all[stmt.name] = true
      ownNames[stmt.name] = true
    for i, stmt in p.stmts:
      var earlier = inherited
      for j in 0 ..< i: earlier[p.stmts[j].name] = true
      var ownNested = initTable[string, bool]()
      for nested in stmt.nested:
        for childStmt in nested.stmts: ownNested[childStmt.name] = true
      var rhsVisible = earlier
      for nestedName in ownNested.keys: rhsVisible[nestedName] = true
      if not cb.binders.isNil:
        for binder in cb.binders(stmt.rhs): rhsVisible[binder] = true
      let bindingName = regionName & stmt.name
      checkFree(stmt.rhs, bindingName, ownNames, binders)
      checkPurity(stmt.rhs, bindingName)
      checkTotality(stmt.rhs, bindingName)
      checkAnfNode(stmt.rhs, bindingName,
                   not cb.isBoundary.isNil and cb.isBoundary(stmt.rhs))
      walkRebuild(stmt.rhs, bindingName)
      checkDanglingNode(stmt.rhs, bindingName, rhsVisible)
      var nestedVisible = earlier
      var childBinders = binders
      if not cb.binders.isNil:
        for binder in cb.binders(stmt.rhs):
          nestedVisible[binder] = true
          childBinders[binder] = true
      for k, nested in stmt.nested:
        checkRegion(nested, nestedVisible,
                    bindingName & ".region" & $k & "/", childBinders)
    checkAnfNode(p.result, regionName & "<result>", false)
    walkRebuild(p.result, regionName & "<result>")
    checkDanglingNode(p.result, regionName & "<result>", all)
    checkPurity(p.result, regionName & "<result>")
    checkTotality(p.result, regionName & "<result>")

  checkRegion(prog, initTable[string, bool](), "", initTable[string, bool]())
  result = violations

proc hasEffect[T](node: T; cb: AnfCallbacks[T]): bool =
  if not cb.isPure.isNil and not cb.isPure(node): return true
  for child in cb.children(node):
    if hasEffect(child, cb): return true
  false

proc effectNames[T](prog: AnfProg[T]; cb: AnfCallbacks[T]): Table[string, bool] =
  var effects = initTable[string, bool]()
  proc rhsEffectful(node: T): bool =
    if not cb.isPure.isNil and not cb.isPure(node): return true
    if cb.isAtomic(node):
      let name = cb.refName(node)
      return name.len > 0 and name in effects
    for child in cb.children(node):
      if rhsEffectful(child): return true
    false
  for stmt in prog.stmts:
    var effectful = rhsEffectful(stmt.rhs)
    for region in stmt.nested:
      if effectNames(region, cb).len > 0: effectful = true
    if effectful: effects[stmt.name] = true
  effects

proc nonTotalNames[T](prog: AnfProg[T]; cb: AnfCallbacks[T]): Table[string, bool] =
  var nonTotals = initTable[string, bool]()
  proc rhsNonTotal(node: T): bool =
    if not cb.isTotal.isNil and not cb.isTotal(node): return true
    if cb.isAtomic(node):
      let name = cb.refName(node)
      return name.len > 0 and name in nonTotals
    for child in cb.children(node):
      if rhsNonTotal(child): return true
    false
  for stmt in prog.stmts:
    var nonTotal = rhsNonTotal(stmt.rhs)
    for region in stmt.nested:
      if nonTotalNames(region, cb).len > 0: nonTotal = true
    if nonTotal: nonTotals[stmt.name] = true
  nonTotals

proc substRefs*[T](node: T; subst: Table[string, T];
                   cb: AnfCallbacks[T]): T =
  ## Replace reference nodes by the substitution table, following alias
  ## chains (a name may map to a reference to another name).
  let name = cb.refName(node)
  if name.len > 0 and name in subst:
    var target = subst[name]
    while cb.refName(target).len > 0 and cb.refName(target) in subst:
      target = subst[cb.refName(target)]
    return target
  if cb.isAtomic(node):
    return node
  var kids: seq[T] = @[]
  for child in cb.children(node):
    kids.add(substRefs(child, subst, cb))
  cb.rebuild(node, kids)

proc toAnf*[T](root: T; cb: AnfCallbacks[T];
               prefix = "t"): AnfProg[T] =
  ## Name every composite subexpression. Each binding's right-hand side
  ## has only atomic children; the result is an atom or a reference.
  var counter = 0
  proc norm(node: T; prog: var AnfProg[T]): T =
    if cb.isAtomic(node):
      return node
    var kids: seq[T] = @[]
    var nested: seq[AnfProg[T]] = @[]
    let region = not cb.isBoundary.isNil and cb.isBoundary(node)
    for child in cb.children(node):
      if region:
        var childProg = AnfProg[T](stmts: @[])
        let childResult = norm(child, childProg)
        childProg.result = childResult
        kids.add(childResult)
        nested.add(childProg)
      else:
        kids.add(norm(child, prog))
    let rebuilt = cb.rebuild(node, kids)
    let name = prefix & $counter
    inc counter
    prog.stmts.add(AnfBinding[T](name: name, rhs: rebuilt, nested: nested))
    cb.makeRef(name)
  var prog = AnfProg[T](stmts: @[])
  prog.result = norm(root, prog)
  prog

proc fromAnf*[T](prog: AnfProg[T]; cb: AnfCallbacks[T]): T =
  ## Expand each binding once, after its earlier dependencies have been
  ## expanded.  The old reverse walk re-substituted the growing result for
  ## every binding, rebuilding the already expanded tree each time.
  var subst = initTable[string, T]()
  proc expand(node: T): T =
    let name = cb.refName(node)
    if name.len > 0 and name in subst:
      return subst[name]
    if cb.isAtomic(node):
      return node
    var kids: seq[T] = @[]
    for child in cb.children(node):
      kids.add(expand(child))
    cb.rebuild(node, kids)
  for originalStmt in prog.stmts:
    var stmt = originalStmt
    if stmt.nested.len > 0:
      var kids: seq[T] = @[]
      let originalKids = cb.children(stmt.rhs)
      for j, child in originalKids:
        if j < stmt.nested.len:
          kids.add(fromAnf(stmt.nested[j], cb))
        else:
          kids.add(child)
      stmt.rhs = cb.rebuild(stmt.rhs, kids)
    subst[stmt.name] = expand(stmt.rhs)
  expand(prog.result)

proc cseAnf*[T](prog: AnfProg[T]; cb: AnfCallbacks[T]): AnfProg[T] =
  ## Drop bindings whose right-hand side duplicates an earlier binding's
  ## key, rewriting later references to the first name. Pure bindings
  ## only; see the header note on effectful nodes.
  var seen = initTable[string, string]()
  var aliases = initTable[string, T]()
  var outProg = AnfProg[T](stmts: @[])
  let effects = effectNames(prog, cb)
  proc rewriteOuterAliases(region: AnfProg[T]; inherited: Table[string, bool]): AnfProg[T] =
    var local = inherited
    for stmt in region.stmts: local[stmt.name] = true
    proc rewrite(node: T): T =
      if cb.isAtomic(node):
        let name = cb.refName(node)
        if name.len > 0 and name notin local and name in aliases:
          var target = aliases[name]
          while cb.refName(target).len > 0 and cb.refName(target) in aliases:
            target = aliases[cb.refName(target)]
          return target
        return node
      var kids: seq[T] = @[]
      for child in cb.children(node): kids.add(rewrite(child))
      cb.rebuild(node, kids)
    var outRegion = region
    for i in 0 ..< outRegion.stmts.len:
      outRegion.stmts[i].rhs = rewrite(outRegion.stmts[i].rhs)
      for j in 0 ..< outRegion.stmts[i].nested.len:
        outRegion.stmts[i].nested[j] =
          rewriteOuterAliases(outRegion.stmts[i].nested[j], local)
    outRegion.result = rewrite(outRegion.result)
    outRegion
  for stmt in prog.stmts:
    var nested: seq[AnfProg[T]] = @[]
    for region in stmt.nested:
      nested.add(cseAnf(region, cb))
    for i in 0 ..< nested.len:
      nested[i] = rewriteOuterAliases(nested[i], initTable[string, bool]())
    let rhs = substRefs(stmt.rhs, aliases, cb)
    let k = cb.key(rhs)
    let effectful = stmt.name in effects
    if k in seen or effectful:
      if effectful:
        outProg.stmts.add(AnfBinding[T](name: stmt.name, rhs: rhs,
                                        nested: nested))
      else:
        aliases[stmt.name] = cb.makeRef(seen[k])
    else:
      seen[k] = stmt.name
      outProg.stmts.add(AnfBinding[T](name: stmt.name, rhs: rhs,
                                      nested: nested))
  outProg.result = substRefs(prog.result, aliases, cb)
  outProg

proc dceAnf*[T](prog: AnfProg[T]; cb: AnfCallbacks[T]): AnfProg[T] =
  ## Drop bindings no later binding and no result references. One
  ## backward walk suffices: a binding's right-hand side only mentions
  ## earlier bindings, so a name is live iff it is used by the result, by
  ## a kept later binding, or by a kept nested region.
  var used = initTable[string, bool]()
  let effects = effectNames(prog, cb)
  let nonTotals = nonTotalNames(prog, cb)
  proc markUsed(node: T) =
    if cb.isAtomic(node):
      let name = cb.refName(node)
      if name.len > 0: used[name] = true
    else:
      for child in cb.children(node): markUsed(child)
  proc markRegionOuterUses(region: AnfProg[T]; inherited: Table[string, bool]) =
    var local = inherited
    for stmt in region.stmts: local[stmt.name] = true
    proc markExternal(node: T) =
      if cb.isAtomic(node):
        let name = cb.refName(node)
        if name.len > 0 and name notin local: used[name] = true
      else:
        for child in cb.children(node): markExternal(child)
    for stmt in region.stmts:
      markExternal(stmt.rhs)
      for nested in stmt.nested:
        markRegionOuterUses(nested, local)
    markExternal(region.result)
  markUsed(prog.result)
  var kept: seq[AnfBinding[T]] = @[]
  for i in countdown(prog.stmts.high, 0):
    let stmt = prog.stmts[i]
    if stmt.name in used or stmt.name in effects or stmt.name in nonTotals:
      markUsed(stmt.rhs)
      var keptStmt = stmt
      for j in 0 ..< keptStmt.nested.len:
        keptStmt.nested[j] = dceAnf(keptStmt.nested[j], cb)
        markRegionOuterUses(keptStmt.nested[j], initTable[string, bool]())
      kept.add(keptStmt)
  kept.reverse()
  AnfProg[T](stmts: kept, result: prog.result)

proc optAnf*[T](prog: AnfProg[T]; cb: AnfCallbacks[T];
                rule: proc(node: T): T): AnfProg[T] =
  ## Apply `rule` to each binding's right-hand side (children already
  ## atomic) and to the final result. A rule that replaces a binding's
  ## right-hand side with an atom drops the binding; later references
  ## are rewritten to the replacement. A rule returning its input means
  ## no rewrite.
  var aliases = initTable[string, T]()
  var outProg = AnfProg[T](stmts: @[])
  for stmt in prog.stmts:
    var nested: seq[AnfProg[T]] = @[]
    for region in stmt.nested:
      nested.add(optAnf(region, cb, rule))
    # A rewrite that replaces a boundary binding's right-hand side with
    # an atom discards its nested regions, so it must never fire when a
    # region contains an effect: the region's bindings exist nowhere
    # else, and dropping them would delete the effect. Pure regions
    # still rewrite (that is the point of the rule).
    var regionEffect = false
    var regionNonTotal = false
    for region in nested:
      if effectNames(region, cb).len > 0: regionEffect = true
      if not cb.isTotal.isNil and nonTotalNames(region, cb).len > 0:
        regionNonTotal = true
    let rhs = substRefs(stmt.rhs, aliases, cb)
    let rewritten = if regionEffect or regionNonTotal: rhs else: rule(rhs)
    if rewritten == rhs:
      ## `==` is identity for ref nodes and structural equality for
      ## value nodes; either way a rule returning an equal node means
      ## no rewrite, which is always a safe reading.
      outProg.stmts.add(AnfBinding[T](name: stmt.name, rhs: rhs,
                                      nested: nested))
    else:
      doAssert cb.isAtomic(rewritten),
        "ANF rewrite must return an atom or its input unchanged"
      aliases[stmt.name] = rewritten
  var res = substRefs(prog.result, aliases, cb)
  let rewrittenRes = rule(res)
  if rewrittenRes == res:
    outProg.result = res
  else:
    doAssert cb.isAtomic(rewrittenRes),
      "ANF rewrite must return an atom or its input unchanged"
    outProg.result = rewrittenRes
  outProg

proc licmAnf*[T](prog: AnfProg[T]; cb: AnfCallbacks[T]): AnfProg[T] =
  ## Hoist pure, total loop/fun-body bindings into the enclosing region.
  ## This pass is deliberately standalone; optAnf's pipeline runs it after
  ## cseAnf and before dceAnf so newly dead bindings can be swept afterward.
  ## Missing safety callbacks conservatively disable motion.
  if cb.isBoundary.isNil or cb.binders.isNil or cb.freeVars.isNil or
     cb.isPure.isNil or cb.isTotal.isNil:
    return prog

  proc hoistRegion(region: AnfProg[T]; boundary: T): seq[AnfBinding[T]] =
    var bound = initTable[string, bool]()
    for stmt in region.stmts: bound[stmt.name] = true
    var hoisted = initTable[string, bool]()
    let boundaryNames = cb.binders(boundary)
    let resultName = cb.refName(region.result)
    var moved: seq[AnfBinding[T]] = @[]
    for stmt in region.stmts:
      var canMove = stmt.nested.len == 0 and cb.isPure(stmt.rhs) and
                    cb.isTotal(stmt.rhs)
      if canMove:
        let vars = cb.freeVars(stmt.rhs)
        # A result with region-local inputs cannot be spliced out without
        # also changing the boundary/result interface. A dependency-free
        # result (including a nullary effect under a deliberately permissive
        # isPure callback) is safe to reference from the parent region.
        if stmt.name == resultName and vars.len > 0:
          canMove = false
        for name in vars:
          if name in boundaryNames:
            canMove = false
          elif name in bound and name notin hoisted:
            canMove = false
      if canMove:
        moved.add(stmt)
        hoisted[stmt.name] = true
    moved

  var outProg = prog
  var i = 0
  while i < outProg.stmts.len:
    var stmt = outProg.stmts[i]
    var movedBefore: seq[AnfBinding[T]] = @[]
    var inserted = 0
    for j in 0 ..< stmt.nested.len:
      stmt.nested[j] = licmAnf(stmt.nested[j], cb)
      let moved = hoistRegion(stmt.nested[j], stmt.rhs)
      if moved.len > 0:
        inserted += moved.len
        var retained: seq[AnfBinding[T]] = @[]
        for candidate in stmt.nested[j].stmts:
          var keep = true
          for movedStmt in moved:
            if candidate.name == movedStmt.name: keep = false
          if keep: retained.add(candidate)
        stmt.nested[j].stmts = retained
        movedBefore.add(moved)
    outProg.stmts[i] = stmt
    if movedBefore.len > 0:
      for k in countdown(movedBefore.high, 0):
        outProg.stmts.insert(movedBefore[k], i)
      i += inserted
    inc i
  outProg
