import Lean
open Lean

/-- D722: classify every declaration of the Step-scope modules downstream of Forms data as per-form (it uses an
`IsaWitness.Std.Forms.*` constant, directly or through another per-form declaration) or generic. -/
def main : IO Unit := do
  let rd (f : String) : IO (List String) := return ((← IO.FS.readFile f).splitOn "\n").filter (· ≠ "")
  let mods := (← rd "/tmp/l62_down.txt").map String.toName
  initSearchPath (← findSysroot)
  let env ← importModules (mods.toArray.map fun m => ({ module := m, importAll := true } : Import)) {}
    (loadExts := false)
  let modOf (c : Name) : Option Name := (env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i.toNat]!
  -- edges only: decl -> used constant, kept when the used constant is Forms data or in the scope;
  -- the fixpoint runs in tools/modeliface_step/d722_cut.py
  let scope : NameSet := (← rd "/tmp/l62_downall.txt").foldl (fun s m => s.insert m.toName) {}
  for m in mods do
    let some idx := env.getModuleIdx? m | continue
    for ci in env.header.moduleData[idx.toNat]!.constants do
      let u := (privateToUserName? ci.name).getD ci.name
      IO.println s!"D\t{m}\t{u}"
      let used := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants |>.getD #[])
      for d in used do
        match modOf d with
        | some dm =>
          if (`IsaWitness.Std.Forms).isPrefixOf dm then IO.println s!"F\t{u}\t{(privateToUserName? d).getD d}\t{dm}"
          else if scope.contains dm then IO.println s!"E\t{u}\t{(privateToUserName? d).getD d}"
        | none => pure ()
