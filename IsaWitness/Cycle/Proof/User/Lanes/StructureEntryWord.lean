/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Lanes.StructureEntryCore
public import IsaWitness.Cycle.Proof.User.Lanes.StructureEncodings

@[expose] public noncomputable section

/-! # L5A (`M3`): `StructureEntryWord` — non-empty changed-lane witness and clearTop bits -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Std.Exception.SvcDecode

namespace IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

variable {real : Type} [SailReal real] {inv : InventoryWitnesses} {s t : State}

/-- Any changed vector lane at a `StructureEntry` forces a non-empty prior successful prefix
and a later failing memory read on the decoded word (`StructureEntryNonEmpty`). -/
theorem StructureEntry.nonEmpty (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    {j : Fin 32} (hne : (projRegs t).vlow j ≠ (projRegs s).vlow j) :
    ∃ w, cycleA64Word s = some w ∧
      ∃ pre i rest, structureTargets w = pre ++ i :: rest ∧ j ∈ pre ∧
        1 ≤ pre.length ∧ 2 ≤ (structureTargets w).length := by
  obtain ⟨w, obs, pre, i, rest, eq, hmem, hlen⟩ := h.changed_in_prefix hword hne
  exact ⟨w, obs, pre, i, rest, eq, hmem, List.length_pos_of_mem hmem, hlen⟩

/-- Bit 31 is clear on all `Ld1LanePost` encodings (`clearTop`). -/
theorem clearTop_ld1LanePost (v : Ld1LanePost.Fields) :
    (Ld1LanePost.encode v).getLsbD 31 = false := by
  simp only [Ld1LanePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

/-- Bit 31 is clear on all `Ld2Lane` encodings (`clearTop`). -/
theorem clearTop_ld2Lane (v : Ld2Lane.Fields) :
    (Ld2Lane.encode v).getLsbD 31 = false := by
  simp only [Ld2Lane.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

/-- Bit 31 is clear on all `Ld3Lane` encodings (`clearTop`). -/
theorem clearTop_ld3Lane (v : Ld3Lane.Fields) :
    (Ld3Lane.encode v).getLsbD 31 = false := by
  simp only [Ld3Lane.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

/-- Bit 31 is clear on all `Ld4Lane` encodings (`clearTop`). -/
theorem clearTop_ld4Lane (v : Ld4Lane.Fields) :
    (Ld4Lane.encode v).getLsbD 31 = false := by
  simp only [Ld4Lane.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

end IsaWitness.Cycle.Proof.User.Lanes
