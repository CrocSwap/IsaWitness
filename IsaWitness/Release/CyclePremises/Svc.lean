/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.CyclePremises.Hyp
public import IsaWitness.Release.CyclePremises.FetchWord
/-! `Premises` for `svc #0`. -/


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
abbrev svcWord : BitVec 32 := 0xd4000001#32

/-- Any form present in `fullInstance.data` has a witness in `fullInventory`. -/
theorem fullInventory_isSome {f : Form} {dat : FormData f}
    (hData : fullInstance.data f = some dat) : (fullInventory f).isSome = true := by
  unfold fullInventory IsaWitness.Forms.Api.Instance.inventory
  split
  · rfl
  · rename_i hd
    rw [hData] at hd
    cases hd

private theorem svc_classify :
    classifyForm svcWord = some Forms.System.Svc.form := by
  decide +kernel

private theorem svc_unique :
    allForms.all (fun f' =>
      decide (f' = Forms.System.Svc.form) || !matchesForm f' svcWord) = true := by
  decide +kernel

/-- All four cycle-theorem premises hold at `stW svcWord` (`svc #0`). -/
theorem premises_svc : Premises (stW svcWord) config request :=
  premises_of_unique svcWord (f := Forms.System.Svc.form) (dat := Forms.System.Svc.data)
    (by rw [svc_classify]; simp)
    (fun f' hf' => by
      rw [svc_classify] at hf'
      cases hf'
      exact fullInventory_isSome (f := Forms.System.Svc.form) (dat := Forms.System.Svc.data) rfl)
    (by decide)
    (by decide)
    (by decide)
    svc_unique
    rfl
    (by decide)

theorem svc_pollSkips : pollSkips svcWord = true := by
  decide +kernel

end IsaWitness.Release.Export.CyclePremises
