/-
Axiom closure of the shipped cone for tools/checks/rwcheck.py (Doug D2588, charter H1).
Input: one argument, a file listing root modules (Release.Signed and *.Export.* modules), one per line. Run with
`lake env` after the land's build. The roots are imported together and every constant declared in their import
closure (Lean's own Init/Std/Lean/Lake excluded; vendored model and private declarations included) is checked:
the constants its type and value reach are walked from the imported bodies (the same walk as Lean.collectAxioms,
with one shared cache; the per-module tables stored in .olean files are not trusted). Only propext,
Classical.choice and Quot.sound may be reached; a declared axiom in the cone fails (it reaches itself).
Output: `BAD<TAB>module<TAB>constant<TAB>names` per offender (the first 200), then
`ok <constants> constant(s), <offenders> offender(s); used: <list>, cache <n>`; exit 1 on any offender.
If the roots cannot be imported together (two modules declare the same name) it prints `CONFLICT<TAB>message` and
exits 3; rwcheck then partitions the roots and checks each part in its own process.
-/
import Lean

open Lean

def allowedNames : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def coreRoots : List Name := [`Init, `Lean, `Std, `Lake]

abbrev WalkM := StateM (Std.HashMap Name NameSet)

partial def closureOf (env : Environment) (c : Name) : WalkM NameSet := do
  if let some s := (← get)[c]? then return s
  modify (·.insert c {})
  let mut acc : NameSet := {}
  let (deps, self) := match env.find? c with
    | some (.axiomInfo v)  => (v.type.getUsedConstants, true)
    | some (.defnInfo v)   => (v.type.getUsedConstants ++ v.value.getUsedConstants, false)
    | some (.thmInfo v)    => (v.type.getUsedConstants ++ v.value.getUsedConstants, false)
    | some (.opaqueInfo v) => (v.type.getUsedConstants ++ v.value.getUsedConstants, false)
    | some (.ctorInfo v)   => (v.type.getUsedConstants, false)
    | some (.recInfo v)    => (v.type.getUsedConstants, false)
    | some (.inductInfo v) => (v.type.getUsedConstants ++ v.ctors.toArray, false)
    | _                    => (#[], false)
  if self then acc := acc.insert c
  for d in deps do
    let s ← closureOf env d
    if !s.isEmpty then acc := s.foldl (·.insert ·) acc
  modify (·.insert c acc)
  return acc

def main (args : List String) : IO UInt32 := do
  let [list] := args | throw (IO.userError "usage: lean --run axiom_closure.lean <file listing root modules>")
  let roots := (← IO.FS.lines list).filter (!·.isEmpty) |>.map String.toName
  initSearchPath (← findSysroot)
  let r ← (importModules (roots.map ({ module := · })) {}).toBaseIO
  let env ← match r with
    | .ok env => pure env
    | .error e =>
      if ((toString e).splitOn "environment already contains").length ≥ 2 then
        IO.println s!"CONFLICT\t{e}"; return 3
      throw e
  let mut cache : Std.HashMap Name NameSet := {}
  let mut n := 0
  let mut nbad := 0
  let mut bad : Array String := #[]
  let mut used : NameSet := {}
  for (c, _) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? c | continue
    let m := env.header.moduleNames[idx.toNat]!
    if coreRoots.contains m.getRoot then continue
    n := n + 1
    let (s, cache') := (closureOf env c).run cache
    cache := cache'
    let off := s.toList.filter (fun a => !allowedNames.contains a)
    used := s.foldl (·.insert ·) used
    unless off.isEmpty do
      nbad := nbad + 1
      if bad.size < 200 then bad := bad.push s!"BAD\t{m}\t{c}\t{off}"
  for b in bad do IO.println b
  IO.println s!"ok {n} constant(s), {nbad} offender(s); used: {used.toList}, cache {cache.size}"
  return if nbad > 0 then 1 else 0
