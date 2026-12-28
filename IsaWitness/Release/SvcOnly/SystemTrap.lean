/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.SystemLead
public import IsaWitness.Release.SvcOnly.Remaining
public import IsaWitness.Release.Export.DispatchAtCall
public import IsaWitness.ModelIface.Step.Interface.S3SysCallsSub
public import IsaWitness.ModelIface.Step.Export.S3Undef

@[expose] public section
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.InstructionFacts
open IsaWitness.Release.Export.Faults
open IsaWitness.ModelIface.Step.S3SysCallsSub
namespace IsaWitness.Release.Export.SvcOnly
set_option autoImplicit false
set_option maxHeartbeats 1200000
local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb IsaWitness.Std.Regime
open IsaWitness.ModelIface.Step.S3DcVa
open IsaWitness.ModelIface.Step.S3SysRegDispatch
theorem systemStepOK {α : Type} {Is Iw E : State → Prop}
    {r : EStateM.Result (Sail.Error exception) State α}
    (h : StepOK Is Iw E r) : RunOK2 Is Iw E r := by
  cases r with
  | ok a t => exact h
  | error e t =>
    cases e with
    | User u =>
      obtain ⟨hAllow, hPost⟩ := h
      exact ⟨by simpa [AllowedExc] using hAllow, hPost⟩
    | _ => exact h.elim

private theorem el2At_eq {W : Footprint} {sX v : State} (hv : ExecInvW W sX v) :
    SimdAccess.el2At v.regs = SimdAccess.el2At sX.regs := by
  have hA := hv.1.2
  have hF : sX.regs.FeatureImpl = v.regs.FeatureImpl := by
    have := congrArg (fun q : Regs => q.FeatureImpl)
      (hA (.field .FeatureImpl) (by unfold Iesb.entryReadLocs; decide))
    simpa [Loc.copy] using this
  have hS : sX.regs.bank_BitVec_64 .SCR_EL3 = v.regs.bank_BitVec_64 .SCR_EL3 := by
    have := congrArg (fun q : Regs => q.bank_BitVec_64 .SCR_EL3)
      (hA (.bBitVec_64 .SCR_EL3) (by unfold Iesb.entryReadLocs; decide))
    simpa [Loc.copy] using this
  unfold SimdAccess.el2At SimdAccess.hasEL2 SimdAccess.hasEL3 SimdAccess.nonSecure
    SimdAccess.secureEL2 SimdAccess.secureEL2Allowed featureAt
  simp only [hF, Register.SCR_EL3, Regs.ref_BitVec_64, hS]


theorem trapAll_nonSvc {W : Footprint} {x : State} : TrapAllOK W x NonSvcExit := by
  intro target ec route supported v hv
  have ready := hv.1.1.1
  have levels : target = EL1 ∨ target = EL2 ∨ target = EL3 :=
    route.imp_right (Or.imp_left And.left)
  have enabled : target = EL2 → SimdAccess.el2At v.regs = true := by
    rcases route with rfl | ⟨rfl, en⟩ | rfl
    · intro h; cases h
    · exact fun _ => (el2At_eq hv).trans en
    · intro h; cases h
  have avail : haveEL v.regs target = true := by
    rcases levels with rfl | rfl | rfl
    · rfl
    · exact availableEL2 (enabled rfl)
    · exact ready.2.2.1
  have nz : target ≠ EL0 := by rcases levels with rfl | rfl | rfl <;> decide
  obtain ⟨mid, rec, same, pa, kind, ns, ni, nf, run⟩ :=
    systemLead target ec v supported ready nz avail
  have phase : CycleExecReady mid :=
    IsaWitness.ModelIface.Step.S3Undef.Facts.see_same_ready
      same.1 same.2.1 same.2.2.1 same.2.2.2 ready
  obtain ⟨t, result, exit⟩ := entry_nonSvc mid target rec v.regs._PC 0 ns ni nf phase
    (same.1 ▸ hv.1.1.2.1)
    ⟨levels, by rw [same.1]; exact avail, by rw [same.1]; exact enabled, kind, pa⟩
  exact ⟨t, run.trans result, exit⟩

theorem trap024_nonSvc {W : Footprint} {x : State} : Trap024OK W x NonSvcExit := by
  intro v target ec hv hec route
  exact trapAll_nonSvc target ec (route.imp_right Or.inl)
    (hec.imp_right (fun h => .inr (.inl h))) v hv

end IsaWitness.Release.Export.SvcOnly
