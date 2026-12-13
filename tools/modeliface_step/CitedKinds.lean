import Lean
open Lean

/-- D724: for wanted Step constants (user names) in the given modules: kind, and the Step-scope constants that a
def's type+value / a theorem's type uses (what Step.Interface.Ready must carry for their statements). -/
def main : IO Unit := do
  let rd (f : String) : IO (List String) := return ((← IO.FS.readFile f).splitOn "\n").filter (· ≠ "")
  let mods := (← rd "/tmp/l62_ckmods.txt").map String.toName
  let want : NameSet := (← rd "/tmp/l62_ckwant.txt").foldl (fun s m => s.insert m.toName) {}
  let scope : NameSet := (← rd "/tmp/l62_all.txt").foldl (fun s m => s.insert m.toName) {}
  initSearchPath (← findSysroot)
  let env ← importModules (mods.toArray.map fun m => ({ module := m, importAll := true } : Import)) {}
    (loadExts := false)
  let modOf (c : Name) : Option Name := (env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i.toNat]!
  for m in mods do
    let some idx := env.getModuleIdx? m | continue
    for ci in env.header.moduleData[idx.toNat]!.constants do
      let u := (privateToUserName? ci.name).getD ci.name
      unless want.contains u do continue
      let kind := match ci with
        | .thmInfo _ => "thm" | .defnInfo _ => "def" | .opaqueInfo _ => "opaque" | .inductInfo _ => "induct"
        | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | .axiomInfo _ => "axiom" | .quotInfo _ => "quot"
      IO.println s!"K\t{u}\t{m}\t{kind}"
      let used := if ci.isTheorem then ci.type.getUsedConstants
        else ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants |>.getD #[])
      for d in used do
        if let some dm := modOf d then
          if scope.contains dm then IO.println s!"U\t{u}\t{(privateToUserName? d).getD d}\t{dm}"
          else IO.println s!"O\t{dm}\t{d}"
