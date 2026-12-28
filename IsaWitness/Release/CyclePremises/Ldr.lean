/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.CyclePremises.Svc
/-! `Premises` for `ldr x0, [sp]`. -/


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
abbrev ldrWord : BitVec 32 := 0xf94003e0#32

private theorem ldr_classify :
    classifyForm ldrWord = some Forms.LoadStore.LdrImmU.form := by
  decide +kernel

private theorem ldr_unique :
    allForms.all (fun f' =>
      decide (f' = Forms.LoadStore.LdrImmU.form) || !matchesForm f' ldrWord) = true := by
  decide +kernel

/-- All four cycle-theorem premises hold at `stW ldrWord` (`ldr x0, [sp]`). -/
theorem premises_ldr : Premises (stW ldrWord) config request :=
  premises_of_unique ldrWord (f := Forms.LoadStore.LdrImmU.form) (dat := Forms.LoadStore.LdrImmU.data)
    (by rw [ldr_classify]; simp)
    (fun f' hf' => by
      rw [ldr_classify] at hf'
      cases hf'
      exact fullInventory_isSome (f := Forms.LoadStore.LdrImmU.form) (dat := Forms.LoadStore.LdrImmU.data) rfl)
    (by decide)
    (by decide)
    (by decide)
    ldr_unique
    rfl
    (by decide)

theorem ldr_pollSkips : pollSkips ldrWord = true := by
  decide +kernel

end IsaWitness.Release.Export.CyclePremises
