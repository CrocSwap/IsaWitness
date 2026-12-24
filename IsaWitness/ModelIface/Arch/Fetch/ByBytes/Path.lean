/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Fetch.ByBytes.Rules
public meta import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Defs
public meta import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public meta import Lean

/-!
# Fetch by bytes, 2: the functions on the fetch path

The lists of functions that are copied and marked, and the command that proves `MemKeep` for
everything else that the path calls. A function missing from a list cannot make a wrong theorem: the
proofs in `Keep*` or `Copy` then fail.
-/

public section
open Lean Elab Command Meta IsaWitness.Std.Kit.Closure ArmFull.Functions

namespace IsaWitness.Std.FetchByBytes

/-- The functions between `__FetchInstr` and the memory read, callees first. They are copied. -/
meta def pathFns : List Name :=
  [``PhysMemRead, ``FetchDescriptor, ``AArch64_S1Walk, ``AArch64_S1Translate,
   ``AArch64_FullTranslate, ``AArch64_TranslateAddress, ``AArch64_MemSingle_read__1,
   ``AArch64_MemSingle_read, ``__FetchInstr]

/-- The functions called from the path that can write memory. The copy marks the memory instead. -/
meta def writers : List Name :=
  [``AArch64_S2Translate, ``AArch64_MemSwapTableDesc, ``AArch32_MemSingle_read]

/-- Everything else the path calls, with all callees, callees first. -/
meta def leafFns : CommandElabM (Array Name) := do
  let env ← getEnv
  let mut order : Array Name := #[]
  let mut seen : NameSet := {}
  for f in pathFns do
    let some (.defnInfo d) := env.find? f | throwError "no definition {f}"
    for u in d.value.getUsedConstants do
      if (`ArmFull).isPrefixOf u && !pathFns.contains u && !writers.contains u
          && u != ``ArmFull.SailME.run then
        for w in callOrder env u do
          unless seen.contains w || w == ``ArmFull.SailME.run do
            seen := seen.insert w
            order := order.push w
  return order

/-- `#keep_leaves lo hi`: `Keep.f : MemKeep (f ..)` for the monadic leaf functions of levels `lo` to
`hi - 1`. A function's level is one more than the highest level of its callees. -/
elab "#keep_leaves " lo:num hi:num : command => do
  let names := (← monadicLevels (← leafFns)).filterMap fun (n, l) =>
    if lo.getNat ≤ l && l < hi.getNat then some n else none
  propGenNames m!"memory unchanged, levels {lo.getNat} to {hi.getNat - 1}: {names.size} functions"
    names (mkCIdent ``MemKeep) (mkIdent `IsaWitness.Std.FetchByBytes.Keep) 
    (← `(tacticSeq| mem_free))

end IsaWitness.Std.FetchByBytes
end
