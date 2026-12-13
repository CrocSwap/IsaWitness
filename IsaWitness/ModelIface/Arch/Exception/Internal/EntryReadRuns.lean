/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.RdSplit

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! The read-only vector-offset and SPSR blocks finish normally on AArch64 exception entry from EL0.
  -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.Kit.StepRuntime

namespace IsaWitness.Std.Exception

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private theorem lowerUsing32_ok (target : BitVec 2) (s : State) (hTarget : target ≠ EL0) (h0 :
    s.regs.PSTATE.EL = EL0)
    (hNo0 : featureAt s.regs .FEAT_AA32EL0 = false)
    (hAbove : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    ∃ t, lowerUsing32 target s = .ok false t := by
  let u := (elIsInHost0 s).2
  have hu : u.regs = s.regs := elIsInHost0_regs s
  have hu0 : u.regs.PSTATE.EL = EL0 := by rw [hu, h0]
  have q0 := VectorEnable.el0Mode_run u hu0 (by rwa [hu]) (by rwa [hu])
  have huNo0 : featureAt u.regs .FEAT_AA32EL0 = false := by rw [hu, hNo0]
  simp only [VectorEnable.el0A32, huNo0, Bool.false_and] at q0
  have q1 : ELUsingAArch32 EL1 u = .ok false (elUsing EL1 u).2 := by
    rw [elUsing_run EL1 u (by decide), elUsing_false EL1 u (by rwa [hu]) (by decide)]
  have hHost : IsInHost () s = .ok (elIsInHost0 s).1 u := by
    simp only [IsInHost, bind, EStateM.bind, PreSail.readReg_apply]
    change ELIsInHost s.regs.PSTATE.EL s = _
    rw [h0, elIsInHost0_run]
  have hc : target = EL1 ∨ target = EL2 ∨ target = EL3 := by
    have hBound := target.isLt
    have hPos : target.toNat ≠ 0 := fun h => hTarget (BitVec.eq_of_toNat_eq h)
    obtain h | h | h : target.toNat = 1 ∨ target.toNat = 2 ∨ target.toNat = 3 := by omega
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
    · exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq h))
  rcases hc with rfl | rfl | rfl
  · have not3 : (EL1 == EL3) = false := by decide
    have not2 : (EL1 == EL2) = false := by decide
    have sub : BitVec.subInt EL1 1 = EL0 := by decide
    cases b : (elIsInHost0 s).1 <;>
      simp [lowerUsing32, not3, not2, sub, bind, EStateM.bind, hHost, b, PreSail.readReg_apply,
        hu0, q0, pure_apply]
  · have not3 : (EL2 == EL3) = false := by decide
    have sub : BitVec.subInt EL2 1 = EL1 := by decide
    cases b : (elIsInHost0 s).1 <;>
      simp [lowerUsing32, not3, sub, bind, EStateM.bind, hHost, b, PreSail.readReg_apply,
        hu0, q0, q1, pure_apply]
  · let v := (el2Enabled s).2
    have hv : v.regs = s.regs := el2Enabled_regs s
    have noA32 : noAArch32Above v.regs := by rwa [hv]
    have run1 : ELUsingAArch32 EL1 v = .ok false (elUsing EL1 v).2 := by
      rw [elUsing_run EL1 v (by decide), elUsing_false EL1 v noA32 (by decide)]
    have run2 : ELUsingAArch32 EL2 v = .ok false (elUsing EL2 v).2 := by
      rw [elUsing_run EL2 v (by decide), elUsing_false EL2 v noA32 (by decide)]
    have en := el2Enabled_run s
    change EL2Enabled () s = .ok (el2Enabled s).1 v at en
    cases b : (el2Enabled s).1 <;>
      simp [lowerUsing32, bind, EStateM.bind, en, b, run1, run2]

theorem voBlock_from_el0_ok (target : BitVec 2) (off : Int) (s : State)
    (hTarget : target ≠ EL0) (h0 : s.regs.PSTATE.EL = EL0)
    (hNo0 : featureAt s.regs .FEAT_AA32EL0 = false)
    (hAbove : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    ∃ t, voBlock target off s = .ok (off + 1024) t := by
  obtain ⟨t, ht⟩ := lowerUsing32_ok target (bumpState 719 s) hTarget h0 hNo0 hAbove h64
  have above : 0 < target.toNat := by
    exact Nat.pos_of_ne_zero (fun h => hTarget (BitVec.eq_of_toNat_eq h))
  refine ⟨t, ?_⟩
  rw [voBlock_eq2]
  simp [voBlock2, bind, EStateM.bind, PreSail.readReg_apply, h0, EL0, above,
    occLabel_run, PreSail.undefined_bool_at, PreSail.chooseAt,
    get, getThe, MonadStateOf.get, EStateM.get, pure_apply, ht]

private theorem factor_ok_ite {ε σ α : Type} (c : Prop) [Decidable c] (a b : α) (s : σ) :
    (if c then (EStateM.Result.ok a s : EStateM.Result ε σ α) else .ok b s) =
      .ok (if c then a else b) s := by
  split <;> rfl

private theorem savedPsr_ok (s : State) (hRW : s.regs.PSTATE.nRW = 0#1)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    ∃ psr, GetPSRFromPSTATE .AArch64_NonDebugState 64 s = .ok psr s := by
  have hMode := usingAArch32_run s hRW h64
  simp [GetPSRFromPSTATE, bind, EStateM.bind, pure_apply, PreSail.readReg_apply, hMode, hRW,
    HavePANExt, HaveMTEExt, HaveGCS, HaveDITExt, HaveUAOExt, HaveFeatNMI, HaveSSBSExt, HaveBTIExt,
    sail_ite_apply, factor_ok_ite, ArmFull.assert, PreSail.assert]

private theorem spsrMid_from_el0 (el : BitVec 2) (psr : BitVec 64) (s : State)
    (hEL : s.regs.PSTATE.EL = EL0) :
    spsrMid el psr s = .ok psr s := by
  have neq : EL0 ≠ EL1 := by decide
  simp [spsrMid_eq, nvAdjCond, bind, EStateM.bind, PreSail.readReg_apply, hEL, neq, pure_apply]

set_option linter.unusedSimpArgs false in
private theorem spsrBti_ok (rec : ExceptionRecord) (psr : BitVec 64) (s : State)
    (hRW : s.regs.PSTATE.nRW = 0#1) (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    ∃ value t, spsrBti rec psr s = .ok value t := by
  have hMode := usingAArch32_run s hRW h64
  cases hb : featureAt s.regs .FEAT_BTI
  · exact ⟨psr, s, by simp [spsrBti, bind, EStateM.bind, HaveBTIExt, hb, pure_apply]⟩
  · by_cases keep : btypePreservedList rec.exceptype = true
    all_goals
      simp only [btypePreservedList, Bool.or_assoc] at keep
      simp [spsrBti, Bool.or_assoc, keep, bind, EStateM.bind, HaveBTIExt, hb, pure_apply, hMode,
      occLabel_run, PreSail.undefined_bool_at, PreSail.chooseAt,
      get, getThe, MonadStateOf.get, EStateM.get, sail_ite_apply,
      ConstrainUnpredictableBool]

theorem spsrBlock_from_el0_ok (el : BitVec 2) (rec : ExceptionRecord) (s : State)
    (hEL : s.regs.PSTATE.EL = EL0) (hRW : s.regs.PSTATE.nRW = 0#1)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    ∃ value t, spsrBlock el rec s = .ok value t := by
  obtain ⟨psr, hPSR⟩ := savedPsr_ok s hRW h64
  obtain ⟨value, t, hBTI⟩ := spsrBti_ok rec psr s hRW h64
  exact ⟨value, t, by
      rw [spsrBlock_eq1]; simp only [bind, EStateM.bind, hPSR, spsrMid_from_el0 el psr s hEL, hBTI]⟩

end IsaWitness.Std.Exception
end

