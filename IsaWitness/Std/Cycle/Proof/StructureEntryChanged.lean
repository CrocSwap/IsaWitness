/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.StructureEntryWord
import all IsaWitness.Std.Cycle.Proof.LaneRunDefs

/-! # D393 StructureEntryChanged: a changed vector lane lies in the strict prefix of the schedule

At a structure-load entry, any vector register whose low 128 bits differ is in the faulting prefix of the decoded
target schedule of the actual word, which then has at least two targets (`StructureEntry.changed`). -/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.LdstKit
open IsaWitness.Std.Forms.SimdStructure IsaWitness.Std.Exception.SvcDecode
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

variable {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
  {real : Type} [SailReal real]

/-- **StructureEntryChanged.** -/
theorem StructureEntry.changed (H : S3Hyp inv s c acc) (h : StructureEntry real inv s t) {j : Fin 32}
    (hj : (projRegs s).vlow j ≠ (projRegs t).vlow j) :
    ∃ w, cycleA64Word s = some w ∧ ∃ prior i rest, structureTargets w = prior ++ i :: rest ∧
      j ∈ prior ∧ 2 ≤ (structureTargets w).length := by
  obtain ⟨w, actual, ⟨pre, i, rest, eq, agree⟩, _⟩ := h.wordBound H
  have mem : j ∈ pre := Classical.byContradiction fun hn => hj (agree.2 j hn)
  have pos : 1 ≤ pre.length := List.length_pos_of_mem mem
  refine ⟨w, actual, pre, i, rest, eq, mem, ?_⟩
  rw [eq, List.length_append, List.length_cons]
  omega

end
end IsaWitness.Std.Cycle.Proof
