/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
import IsaWitness.ModelIface.Arch.Exception.Internal.Irq

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! The branch-address calculation finishes for an implemented AArch64 exception target. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime
open IsaWitness.Std.Kit.StepRuntime

namespace IsaWitness.Std.Exception

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

private theorem elUsingAbove_run (el : BitVec 2) (s : State)
    (no32 : noAArch32Above s.regs) (hne : el ≠ EL0) :
    ELUsingAArch32 el s = .ok false (elUsing el s).2 := by
  rw [elUsing_run el s hne, elUsing_false el s no32 hne]

private theorem elIsInHost_ok (el : BitVec 2) (s : State) (no32 : noAArch32Above s.regs) :
    ∃ b t, ELIsInHost el s = .ok b t ∧ t.regs = s.regs := by
  let u := (elUsing EL2 s).2
  have hMode : ELUsingAArch32 EL2 s = .ok false u := elUsingAbove_run EL2 s no32 (by decide)
  have hu : u.regs = s.regs := elUsing_regs EL2 s
  have hEn : EL2Enabled () u = .ok (el2Enabled u).1 (el2Enabled u).2 := el2Enabled_run u
  have he : (el2Enabled u).2.regs = s.regs := (el2Enabled_regs u).trans hu
  simp only [EL2] at hMode
  obtain rfl | rfl | rfl | rfl := bv2_cases el
  · exact ⟨_, _, elIsInHost0_run s, elIsInHost0_regs s⟩
  all_goals
    cases hv : featureAt s.regs .FEAT_VHE <;>
      cases en : (el2Enabled u).1 <;>
        simp (config := {decide := true}) [ELIsInHost, HaveVirtHostExt, feature_run, hv, bind,
            EStateM.bind, hMode,
          hEn, en, pure_apply, PreSail.readReg_apply, hu, he, EL0, EL1, EL2, EL3]
  by_cases hE2H : _get_HCR_EL2_Type_E2H (s.regs.bank_BitVec_64 .HCR_EL2) = 1#1 <;>
    simp [hE2H, he]

private theorem factor_ok_ite {ε σ α : Type} (c : Prop) [Decidable c] (a b : α) (s : σ) :
    (if c then (EStateM.Result.ok a s : EStateM.Result ε σ α) else .ok b s) =
      .ok (if c then a else b) s := by split <;> rfl

private theorem effectiveTbi_entry_ok (addr : BitVec 64) (el : BitVec 2) (s : State)
    (hne : el ≠ EL0) (haveLevel : haveEL s.regs el = true) (no32 : noAArch32Above s.regs) :
    ∃ b t, EffectiveTBI addr true el s = .ok b t ∧ t.regs = s.regs := by
  let u := bumpState 568 (bumpState 567 s)
  let v := (elUsing el u).2
  have hMode : ELUsingAArch32 el u = .ok false v := elUsingAbove_run el u no32 hne
  have hv : v.regs = s.regs := elUsing_regs el u
  obtain ⟨host, w, hHost, hw⟩ := elIsInHost_ok el v (hv ▸ no32)
  have hw' := hw.trans hv
  have hLevel : HaveEL el u = .ok true u := by rw [IsaWitness.Std.Regime.haveEL_run]; exact congrArg
                                                 (fun b => EStateM.Result.ok b u) haveLevel
  have hRegime : S1TranslationRegime el u = .ok el u := by
      simp [S1TranslationRegime, hne, pure_apply]
  have hPac (t : State) : HavePACExt () t = .ok (featureAt t.regs .FEAT_PAuth) t := feature_run _ _
  have hVhe (t : State) : HaveVirtHostExt () t = .ok (featureAt t.regs .FEAT_VHE) t := feature_run _
      _
  dsimp only [u] at hMode hLevel hRegime
  obtain e | rfl | rfl | rfl := bv2_cases el
  · exact False.elim (hne e)
  all_goals
    cases hp : featureAt s.regs .FEAT_PAuth <;>
      cases hvirt : featureAt s.regs .FEAT_VHE <;>
      cases host <;>
        simp (config := {decide := true}) [EffectiveTBI, bind, EStateM.bind, occLabel_run,
          PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
              EStateM.get,
          pure_apply, hLevel, hRegime, hMode, ArmFull.assert, PreSail.assert, hVhe, hPac,
          PreSail.readReg_apply, hvirt, hp, hv, hw', hHost, EL0, EL1, EL2, EL3,
          sail_ite_apply, factor_ok_ite]

  all_goals first
    | exact ⟨_, v, ⟨rfl, rfl⟩, hv⟩
    | exact ⟨_, w, ⟨rfl, rfl⟩, hw'⟩

private theorem addrTop_entry_ok (addr : BitVec 64) (el : BitVec 2) (s : State)
    (hne : el ≠ EL0) (haveLevel : haveEL s.regs el = true) (no32 : noAArch32Above s.regs) :
    ∃ n t, AddrTop addr true el s = .ok n t ∧ t.regs = s.regs ∧ (n = 55 ∨ n = 63) := by
  let u := (elUsing el s).2
  have hu : u.regs = s.regs := elUsing_regs el s
  have mode : ELUsingAArch32 el s = .ok false u := elUsingAbove_run el s no32 hne
  obtain ⟨b, w, hTbi, hRegs⟩ := effectiveTbi_entry_ok addr el u hne (hu ▸ haveLevel) (hu ▸ no32)
  by_cases hb : b = 1#1
  · refine ⟨55, w, ?_, hRegs.trans hu, Or.inl rfl⟩
    simp [AddrTop, bind, EStateM.bind, IsaWitness.Std.Regime.haveEL_run, haveLevel, hne,
        S1TranslationRegime,
      ArmFull.assert, PreSail.assert, pure_apply, mode, hTbi, hb]
  · refine ⟨63, w, ?_, hRegs.trans hu, Or.inr rfl⟩
    simp [AddrTop, bind, EStateM.bind, IsaWitness.Std.Regime.haveEL_run, haveLevel, hne,
        S1TranslationRegime,
      ArmFull.assert, PreSail.assert, pure_apply, mode, hTbi, hb]

theorem branchAddr_entry_ok (addr : BitVec 64) (el : BitVec 2) (s : State)
    (hel : s.regs.PSTATE.EL = el)
    (hne : el ≠ EL0) (haveLevel : haveEL s.regs el = true) (no32 : noAArch32Above s.regs)
    (hRW : s.regs.PSTATE.nRW = 0#1) (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    ∃ address t, AArch64_BranchAddr addr el s = .ok address t ∧ t.regs = s.regs := by
  have hU := usingAArch32_run s hRW h64
  obtain ⟨n, u, hTop, hu, hn⟩ := addrTop_entry_ok addr el s hne haveLevel no32
  obtain h | h := hn
  · rw [h] at hTop
    obtain ⟨host, v, hv, hvRegs⟩ := elIsInHost_ok el u (hu ▸ no32)
    have cur : (Register.PSTATE.get u.regs).EL = el := hu ▸ hel
    have hHost : IsInHost () u = .ok host v := by
      simp only [IsInHost, bind, EStateM.bind, PreSail.readReg_apply, cur, hv]
    by_cases same : el = EL1
    · rw [same] at hTop
      suffices ∃ out, AArch64_BranchAddr addr el s = .ok out u by
        obtain ⟨out, hOut⟩ := this
        exact ⟨out, u, hOut, hu⟩
      simp [AArch64_BranchAddr, bind, EStateM.bind, pure_apply, ArmFull.assert, PreSail.assert, hU,
          hTop, same, hne]
    · suffices ∃ out, AArch64_BranchAddr addr el s = .ok out v by
        obtain ⟨out, hOut⟩ := this
        exact ⟨out, v, hOut, hvRegs.trans hu⟩
      simp [AArch64_BranchAddr, bind, EStateM.bind, pure_apply, ArmFull.assert, PreSail.assert,
        hU, hTop, hne, same, hHost, sail_ite_apply]
  · rw [h] at hTop
    exact ⟨addr, u, by simp [AArch64_BranchAddr, bind, EStateM.bind, pure_apply, ArmFull.assert,
      PreSail.assert, hU, hTop], hu⟩

end IsaWitness.Std.Exception
end

