/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.CallRun
public import IsaWitness.ModelIface.Step.Export.UserBti
/-! The branch target exception does not enter with class 21. -/


@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception
open IsaWitness.ModelIface.Model IsaWitness.Release.Export.FormInventory
open IsaWitness.Forms.Impl

set_option autoImplicit false
set_option maxRecDepth 8192

namespace IsaWitness.Release.Export.SvcOnly

local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier

/-- `AArch64_BranchTargetException` enters as `.otherSync` (not class 21). -/
theorem bti_nonSvcCalls {W : Footprint} {sX : State} :
    NonSvcCalls W [.branchTargetException] sX := by
  have hB : IsaWitness.ModelIface.Step.UserBti.Facts := inferInstance
  intro α c u hk hi _
  cases c with
  | exc op =>
    cases op with
    | branchTargetException va =>
      have frame := hi.1.1.2.1
      obtain ⟨el, rec, entry, t, lvl, ty, _, _, _, _, run, ht, hr, _, _, spe, ss⟩ :=
        hB.bti_take va u hi.1.1.1 frame.1.1 frame.1.2.1 frame.2 hi.1.1.2.2.2.1
      have nec := esr_ne_svc_of_receipt (lvl.imp_right Or.inl)
        (by rw [ty]; intro h; cases h) (by rw [ty]; intro h; cases h) (by rw [ty]; intro h; cases h) ht hr
      have exit : NonSvcExit t := fun _ => ⟨⟨spe, ss⟩, nec⟩
      exact ⟨fun _ => runOK2_of_taken_nonSvc run exit, fun _ => runOK2_of_taken_nonSvc run exit⟩
    | _ => simp [Call.kind, Exc.kind] at hk
  | mem op => cases op <;> simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | _ => simp [Call.kind] at hk

end IsaWitness.Release.Export.SvcOnly
