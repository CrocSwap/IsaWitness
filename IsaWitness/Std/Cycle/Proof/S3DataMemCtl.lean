/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Std.Cycle.DataMemory
public import IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm

/-! # S3 data-memory backing: negative control on the pilot

The pilot fetch state maps VA = PA through a 1 GiB level-1 block with EL0 read/write access, but backs only 20 bytes.
A data read of VA `0x1000` translates (ok) to PA `0x1000`, which is not backed: the pilot violates
`DataMemoryBacked`, and an `LDR` from there would end in `OutOfMemoryRange`. This is the gap the amendment closes. -/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate

namespace IsaWitness.Std.Cycle.Proof.S3DataMemCtl

private theorem cfg1_isSome : (cfgAt (witState witMemMapped) 0x1000#64).isSome = true := by
  decide +kernel

private noncomputable def cfg1 : Translate.Cfg := (cfgAt (witState witMemMapped) 0x1000#64).get cfg1_isSome

private def rdAccess : Access := { fetch := false, read := true, write := false, aligned := true }

private def okAtB (alt : Alt) : Bool := match alt.outcome with | .ok pa _ _ _ => pa == 0x1000 | _ => false

private theorem okAt1 : ((translate cfg1 (memOf (witState witMemMapped)) rdAccess 0x1000#64).alts.any okAtB) = true := by
  rw [memOf_witMapped]
  decide +kernel

private theorem unbacked1 : ((witState witMemMapped).mem.get? 0x1000).isSome = false := by
  show ((insertEntries mappedEntries ∅).get? _).isSome = false
  rw [insertEntries_get?_empty]
  decide

/-- The pilot's mapped fetch state. -/
public noncomputable def pilotMappedState : State := witState witMemMapped

private theorem not_backed : ¬ DataMemoryBacked (witState witMemMapped) := by
  intro h
  obtain ⟨alt, hm, hp⟩ := List.any_eq_true.1 okAt1
  cases ho : alt.outcome with
  | fault k l => simp [okAtB, ho] at hp
  | ok pa attrs nG gp =>
    have hp : pa = 0x1000 := by simpa [okAtB, ho] using hp
    subst hp
    have hb := (h.pageBacked 0x1000#64 cfg1 (Option.some_get _).symm rdAccess rfl alt hm _ attrs nG gp ho).2 0
      (by decide)
    have : ((witState witMemMapped).mem.get? (pageBase 0x1000 + 0)).isSome = true := hb.1
    simp only [pageBase] at this
    rw [unbacked1] at this
    exact Bool.false_ne_true this

/-- **Negative control.** The pilot fetch state is not data-memory backed. -/
public theorem pilot_not_dataMemoryBacked : ¬ DataMemoryBacked pilotMappedState := not_backed

end IsaWitness.Std.Cycle.Proof.S3DataMemCtl
