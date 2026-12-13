import Lean
open Lean

/-- Private constants of an `import all` target that a user module's own declarations reference. -/
def main : IO Unit := do
  let rd (f : String) : IO (List String) := return ((← IO.FS.readFile f).splitOn "\n").filter (· ≠ "")
  let all ← rd "/tmp/l62_all.txt"
  let unb ← rd "/tmp/l62_unbuilt.txt"
  let users ← rd "/tmp/l62_iausers.txt"
  let ia ← rd "/tmp/l62_ia.txt"
  let mods := (all.filter (fun m => !unb.contains m)).map String.toName
  let iaSet : NameSet := ia.foldl (fun s m => s.insert m.toName) {}
  let userSet : NameSet := users.foldl (fun s m => s.insert m.toName) {}
  initSearchPath (← findSysroot)
  let env ← importModules (mods.toArray.map fun m => ({ module := m, importAll := true } : Import)) {} (loadExts := false)
  let modOf (c : Name) : Option Name := (env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i.toNat]!
  let mut out : Std.HashSet String := {}
  let chunk ← rd "/tmp/l62_chunk.txt"
  for umS in chunk do
   let um := umS.toName
   let some idx := env.getModuleIdx? um | continue
   for ci in env.header.moduleData[idx.toNat]!.constants do
    let used := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants |>.getD #[])
    for d in used do
      if isPrivateName d then
        if let some dm := modOf d then
          if dm != um && iaSet.contains dm then
            out := out.insert s!"{dm}\t{(privateToUserName? d).getD d}\t{um}"
  for l in out.toList do IO.println l
  IO.eprintln s!"{out.size} refs"
