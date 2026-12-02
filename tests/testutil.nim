import std/[os, osproc, strutils]

proc compileNim*(source, exe, dir: string; nimcache = "") =
  let nim = findExe("nim")
  doAssert nim.len > 0, "nim compiler not found on PATH"
  let cache = if nimcache.len == 0: dir / "nimcache" else: nimcache
  createDir(cache)
  let c = execCmdEx(quoteShell(nim) & " c --hints:off --nimcache:" & quoteShell(cache) &
    " --out:" & quoteShell(exe) & " " & quoteShell(source),
    {poUsePath, poStdErrToStdOut}, workingDir = dir)
  doAssert c.exitCode == 0, "generated residual did not compile/run:\n" & c.output

proc runExe*(exe, dir: string; args: string = ""): string =
  ## `args` is always passed as exactly one argv entry — an empty string
  ## when omitted, not zero entries. That is load-bearing: the automata
  ## residual reads `paramStr(1)` unconditionally, and its empty-input
  ## case passes `args = ""`. Residuals that take no args never read argv,
  ## so the extra empty entry is unobservable for them.
  let command = quoteShell(exe) & " " & (if args.len == 0: "\"\"" else: quoteShell(args))
  let r = execCmdEx(command, {poUsePath, poStdErrToStdOut}, workingDir = dir)
  doAssert r.exitCode == 0, "generated residual did not compile/run:\n" & r.output
  r.output.strip

proc compileRun*(source, exe, dir: string; args: string = ""; nimcache = ""): string =
  compileNim(source, exe, dir, nimcache)
  runExe(exe, dir, args)
