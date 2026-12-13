/-
Header parser for tools/checks/rwcheck.py (D566 item 1): Lean's own parser, not a regex.
Input: one argument, a file listing Lean source paths, one per line.
Output: one JSON object per path, in order:
  {"path": p, "module": true|false, "end": <byte offset where the header ends>,
   "imports": [[name, importAll, isExported, isMeta], ...]}
or {"path": p, "error": "..."} when the header does not parse.
-/
import Lean

open Lean

def main (args : List String) : IO UInt32 := do
  let [list] := args | throw (IO.userError "usage: lean --run land_imports.lean <file listing paths>")
  for path in (← IO.FS.lines list) do
    if path.isEmpty then continue
    let input ← IO.FS.readFile path
    let inputCtx := Parser.mkInputContext input path
    let (header, state, messages) ← Parser.parseHeader inputCtx
    if messages.hasErrors then
      IO.println (Json.compress (Json.mkObj [("path", path), ("error", "invalid Lean module header")]))
      continue
    let imports := (Elab.HeaderSyntax.imports header (includeInit := false)).toList.map fun i =>
      Json.arr #[toJson i.module.toString, toJson i.importAll, toJson i.isExported, toJson i.isMeta]
    IO.println (Json.compress (Json.mkObj [("path", path), ("module", toJson (Elab.HeaderSyntax.isModule header)),
      ("end", toJson state.pos.byteIdx), ("imports", Json.arr imports.toArray)]))
  return 0
