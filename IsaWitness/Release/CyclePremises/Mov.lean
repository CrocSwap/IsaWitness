/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.CyclePremises.Svc
/-! `Premises` for `mov x8, #94`. -/


@[expose] public section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (config)
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.AllForms
open IsaWitness.Forms.Impl
open IsaWitness.Release.Instruction.Atomic.Synthetic

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

namespace IsaWitness.Release.Export.CyclePremises

/-- The instruction word of this file. -/
abbrev movWord : BitVec 32 := 0xd2800bc8#32

private theorem mov_classify :
    classifyForm movWord = some Forms.MoveWide.Movz.form := by
  decide +kernel

private theorem mov_unique :
    allForms.all (fun f' =>
      decide (f' = Forms.MoveWide.Movz.form) || !matchesForm f' movWord) = true := by
  decide +kernel

/-- All four cycle-theorem premises hold at `stW movWord` (`mov x8, #94`). -/
theorem premises_mov : Premises (stW movWord) config request :=
  premises_of_unique movWord (f := Forms.MoveWide.Movz.form) (dat := Forms.MoveWide.Movz.data)
    (by rw [mov_classify]; simp)
    (fun f' hf' => by
      rw [mov_classify] at hf'
      cases hf'
      exact fullInventory_isSome (f := Forms.MoveWide.Movz.form) (dat := Forms.MoveWide.Movz.data) rfl)
    (by decide)
    (by decide)
    (by decide)
    mov_unique
    rfl
    (by decide)

theorem mov_pollSkips : pollSkips movWord = true := by
  decide +kernel

end IsaWitness.Release.Export.CyclePremises
