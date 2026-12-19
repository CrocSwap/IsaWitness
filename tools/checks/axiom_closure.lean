/-
Axiom closure of the shipped cone for tools/checks/rwcheck.py (Doug D2588, charter H1).
Input: one argument, a file listing every module of the shipped cone (Release.Signed, every *.Export.* module and
their import closure, vendored model included), one per line. Run with `lake env` after the land's build.

For each module this reads the axiom table Lean itself writes into the module's .olean when it compiles it
(Lean.collectAxioms' exportedAxiomsExt: one row per exported constant, with every axiom its type and body reach
through any module, private declarations included). Every constant must depend on no axiom other than propext,
Classical.choice and Quot.sound; an `axiom` declared in the cone fails (it depends on itself). Fail closed: a
module with exported constants but no table, or a constant missing from its module's table, is an offender.
Private constants are covered through the exported constants that use them.

Output: `BAD<TAB>module<TAB>constant<TAB>axioms` per offender (the first 200), then
`ok <constants> constant(s) in <modules> module(s), <offenders> offender(s); axioms used: <list>`.
Exit 1 on any offender.
-/
import Lean

open Lean

def allowedAxioms : List String := ["propext", "Classical.choice", "Quot.sound"]

unsafe def main (args : List String) : IO UInt32 := do
  let [list] := args | throw (IO.userError "usage: lean --run axiom_closure.lean <file listing cone modules>")
  let mods := (← IO.FS.lines list).filter (!·.isEmpty) |>.map String.toName
  if mods.isEmpty then throw (IO.userError "axiom_closure: no modules")
  initSearchPath (← findSysroot)
  let mut bad : Array String := #[]
  let mut nbad := 0
  let mut n := 0
  let mut used : Std.HashSet String := {}
  for m in mods do
    let f ← findOLean m
    unless ← f.pathExists do
      throw (IO.userError s!"axiom_closure: {m}: no .olean at {f} (build first)")
    let (d, region) ← CompactedRegion.read (α := ModuleData) f #[]
    let mut table : Option (Array (Name × Array Name)) := none
    for (extName, es) in d.entries do
      if extName.toString.endsWith "exportedAxiomsExt" then
        table := some (unsafeCast es)
    let mut lines : Array String := #[]
    let mut localBad := 0
    let mut seen : Std.HashSet Name := {}
    match table with
    | none =>
      if d.constNames.size > 0 then
        localBad := localBad + 1
        lines := lines.push s!"BAD\t{m}\t*\tno axiom table in {f} ({d.constNames.size} constant(s))"
    | some rows =>
      for (c, axs) in rows do
        seen := seen.insert c
        let offending := axs.filter (fun a => !allowedAxioms.contains a.toString)
        for a in axs do used := used.insert a.toString
        unless offending.isEmpty do
          localBad := localBad + 1
          lines := lines.push s!"BAD\t{m}\t{c}\t{offending.toList}"
      for c in d.constNames do
        unless seen.contains c do
          localBad := localBad + 1
          lines := lines.push s!"BAD\t{m}\t{c}\tnot in the module's axiom table"
    n := n + d.constNames.size
    nbad := nbad + localBad
    for l in lines do
      if bad.size < 200 then bad := bad.push l
    let _ := region  -- regions stay mapped until exit (names in them may still be referenced)
  for b in bad do IO.println b
  let usedList := used.toArray.qsort (· < ·)
  IO.println s!"ok {n} constant(s) in {mods.size} module(s), {nbad} offender(s); axioms used: {usedList.toList}"
  return if nbad > 0 then 1 else 0
