/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3Straddle
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Regime
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Cycle IsaWitness.Std.Mem
open IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Leak.WalkRegime

namespace IsaWitness.ModelIface.Step.S3Straddle
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

variable [IsaWitness.ModelIface.Step.StepFacts]

source_success_projection_frame haltingAllowed_regs :
  (fun (_ : Unit) => HaltingAllowed ()) using (fun s : State => s.regs)

private theorem host0R_congr {r1 r2 : Regs} (hf : r1.FeatureImpl = r2.FeatureImpl)
    (h3 : Register.SCR_EL3.get r1 = Register.SCR_EL3.get r2)
    (hs : Register.SCR.get r1 = Register.SCR.get r2)
    (hh : Register.HCR_EL2.get r1 = Register.HCR_EL2.get r2) : host0R r1 = host0R r2 := by
  unfold host0R el2EnabledR elUsingR secBelowR scrGen haveEL haveAArch64 haveAArch32EL featureAt
  rw [hf, h3, hs, hh]

private theorem el0E0pd1_spec {r : Regs} (h : EL0E0pd1 r) :
    featureAt r .FEAT_E0PD = true ∧
      if host0R r then _get_TCR_EL2_Type_E0PD1 (Register.TCR_EL2.get r) = 1#1
      else _get_TCR_EL1_Type_E0PD1 (Register.TCR_EL1.get r) = 1#1 := by
  unfold EL0E0pd1 EL0E0pd1Of at h
  obtain ⟨hf, ht⟩ := h
  refine ⟨hf, ?_⟩
  rw [host0_fst] at ht
  have ite_imp : ∀ {b1 b2 : Bool} {A B : Prop}, b1 = b2 →
      (if b1 then A else B) → (if b2 then A else B) := fun h => h ▸ id
  exact ite_imp (by apply host0R_congr <;> rfl) ht

private theorem host0_of_regimeV {r : Regs} {g : Regime} (h : regimeV r = some g) :
    (g = .Regime_EL20 → host0R r = true) ∧ (g = .Regime_EL10 → host0R r = false) := by
  unfold regimeV at h
  cases hs : secV r.PSTATE.EL r <;> rw [hs] at h
  · cases h
  · simp only [Option.map_some, Option.some.injEq] at h
    subst h
    constructor <;> intro hg
    · cases hh : host0R r
      · exfalso; simp only [hh] at hg; split at hg <;> simp at hg
      · rfl
    · cases hh : host0R r
      · rfl
      · exfalso; simp only [hh] at hg; split at hg <;> simp at hg

theorem el0_regime_e0pd1_pf {s : State} {reg : Regime}
    (hrme : featureAt s.regs .FEAT_RME = false)
    (hreg : Translate.runVal (TranslationRegime EL0) s = some reg)
    (hk : EL0E0pd1 s.regs) :
    featureAt s.regs .FEAT_E0PD = true ∧
      (reg = .Regime_EL20 → _get_TCR_EL2_Type_E0PD1 (Register.TCR_EL2.get s.regs) = 1#1) ∧
      (reg = .Regime_EL10 → _get_TCR_EL1_Type_E0PD1 (Register.TCR_EL1.get s.regs) = 1#1) := by
  rw [runVal_regime s hrme] at hreg
  obtain ⟨hf, ht⟩ := el0E0pd1_spec hk
  obtain ⟨h20, h10⟩ := host0_of_regimeV hreg
  refine ⟨hf, fun h => ?_, fun h => ?_⟩
  · simpa only [h20 h, ↓reduceIte] using ht
  · simpa only [h10 h, Bool.false_eq_true, ↓reduceIte] using ht

theorem bigEndian_eq_of_regs_pf (acctype : AccessType)
    (hNotNV2 : (acctype == .AccessType_NV2) = false)
    {s t : State}
    (hELt : t.regs.PSTATE.EL = 0#2) (hNRWt : t.regs.PSTATE.nRW = 0#1)
    (h32t : noAArch32Above t.regs) (h64t : featureAt t.regs .FEAT_AA64EL0 = true)
    (hELs : s.regs.PSTATE.EL = 0#2) (hNRWs : s.regs.PSTATE.nRW = 0#1)
    (hFI : s.regs.FeatureImpl = t.regs.FeatureImpl)
    (hHCR : Register.HCR_EL2.get s.regs = Register.HCR_EL2.get t.regs)
    (hSCR : Register.SCR_EL3.get s.regs = Register.SCR_EL3.get t.regs)
    (hS1 : Register.SCTLR_EL1.get s.regs = Register.SCTLR_EL1.get t.regs)
    (hS2 : Register.SCTLR_EL2.get s.regs = Register.SCTLR_EL2.get t.regs) :
    Translate.runVal (BigEndian acctype) t = Translate.runVal (BigEndian acctype) s := by
  have hPreT : LdstKit.BigEnd.bigEndPre t.regs := ⟨hELt, hNRWt, h32t, h64t⟩
  have hPreS : LdstKit.BigEnd.bigEndPre s.regs := by
    refine ⟨hELs, hNRWs, ?_, ?_⟩
    · simp only [noAArch32Above, featureAt, hFI]; exact h32t
    · simp only [featureAt, hFI]; exact h64t
  have hRunT : Translate.runVal (BigEndian acctype) t = some (LdstKit.BigEnd.bigEnd0 t.regs) := by
    unfold Translate.runVal
    rw [LdstKit.BigEnd.bigEndian_run' acctype hNotNV2 t hPreT]
  have hRunS : Translate.runVal (BigEndian acctype) s = some (LdstKit.BigEnd.bigEnd0 s.regs) := by
    unfold Translate.runVal
    rw [LdstKit.BigEnd.bigEndian_run' acctype hNotNV2 s hPreS]
  rw [hRunT, hRunS]
  congr 1
  unfold LdstKit.BigEnd.bigEnd0 LdstKit.sctlr0 SimdAccess.hostAt SimdAccess.hostBits
    SimdAccess.el2At SimdAccess.hasEL2 SimdAccess.hasEL3 SimdAccess.nonSecure
    SimdAccess.secureEL2 SimdAccess.secureEL2Allowed
  simp only [hHCR, hSCR, hS1, hS2, featureAt, hFI]; rfl

theorem el0_scope_debug_of_regs_pf {s t : State} (hr : t.regs = s.regs)
    (u : Debug.UserCtx s) (off : Debug.Off s)
    (noRme : featureAt s.regs .FEAT_RME = false) (sec : security0 s.regs = .SS_NonSecure) :
    (∃ g, runVal (AArch64_GenerateDebugExceptions ()) t = some g ∧
        (g = false ∨ _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get t.regs) = 0#1)) ∧
      runVal (HaltOnBreakpointOrWatchpoint ()) t = some false := by
  obtain ⟨g, _, generated, _⟩ := generateNS t (hr.symm ▸ u.el0) (hr.symm ▸ u.noAArch32Above)
    (hr.symm ▸ u.securityEncoding) (hr.symm ▸ sec)
  refine ⟨⟨g, by simp only [runVal, generated], .inr (hr.symm ▸ off.mdscr.2)⟩, ?_⟩
  obtain ⟨b, t1, allowed⟩ := haltingAllowed_ok t (hr.symm ▸ noRme) (hr.symm ▸ u.noAArch32Above)
    (fun h => absurd ((hr.symm ▸ u.el0).symm.trans h) (by decide))
  have hr1 : t1.regs = s.regs := (haltingAllowed_regs () t b t1 allowed).trans hr
  obtain ⟨w, answer, hde, _, _⟩ := off.noHalt.edscr
  obtain ⟨_, hrun, _⟩ := answer s ⟨rfl, rfl, rfl, rfl⟩
  simp only [EDSCR_read, bind, EStateM.bind, pure, EStateM.pure,
    PreSail.readReg, get, getThe, MonadStateOf.get, EStateM.get] at hrun
  have hval := (EStateM.Result.ok.inj hrun).1
  have hread : EDSCR_read () t1 = .ok w t1 := by
    simp only [EDSCR_read, bind, EStateM.bind, pure, EStateM.pure,
      PreSail.readReg, get, getThe, MonadStateOf.get, EStateM.get, hr1]
    exact congrArg (fun v => EStateM.Result.ok v t1) hval
  cases b <;> simp [HaltOnBreakpointOrWatchpoint, runVal, bind, EStateM.bind, allowed, hread,
    hde, pure, EStateM.pure]

end IsaWitness.ModelIface.Step.S3Straddle
