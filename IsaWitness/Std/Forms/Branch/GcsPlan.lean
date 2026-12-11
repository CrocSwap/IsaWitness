/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.Branch.GcsPlan.Defs
import all IsaWitness.Std.Kit.Branch.GcsPlan.Defs
public import IsaWitness.Std.Kit.Branch.GcsPlan.Hcrx
import all IsaWitness.Std.Kit.Branch.GcsPlan.Hcrx
public import IsaWitness.Std.Forms.Branch.Address
public import IsaWitness.Std.Forms.AddSubImm.Core

@[expose] public section

open ArmFull ArmFull.Functions Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess

namespace IsaWitness.Std.Forms.Branch

set_option autoImplicit false
set_option maxRecDepth 2048
set_option linter.unusedSimpArgs false

private theorem gcsAgree {ls : List Loc} {r t : Regs}
    (mem : ∀ l ∈ gcsGateReads, l ∈ ls) (h : Agree ls r t) :
    r.FeatureImpl = t.FeatureImpl ∧
    r.bank_BitVec_64 .SCR_EL3 = t.bank_BitVec_64 .SCR_EL3 ∧
    r.bank_BitVec_64 .HCR_EL2 = t.bank_BitVec_64 .HCR_EL2 ∧
    r.bank_BitVec_64 .HCRX_EL2 = t.bank_BitVec_64 .HCRX_EL2 ∧
    r.bank_BitVec_64 .GCSCRE0_EL1 = t.bank_BitVec_64 .GCSCRE0_EL1 :=
  ⟨agree_features h (mem _ (by decide)), agree_b64 h _ (mem _ (by decide)), agree_b64 h _ (mem _ (by decide)),
    agree_b64 h _ (mem _ (by decide)), agree_b64 h _ (mem _ (by decide))⟩

theorem gcsSitesAgree {ls : List Loc} {r t : Regs}
    (mem : ∀ l ∈ gcsGateReads, l ∈ ls) (h : Agree ls r t) :
    gcsPushSites r = gcsPushSites t := by
  obtain ⟨f, scr, hcr, _, gcs⟩ := gcsAgree mem h
  simp only [gcsPushSites, gcsSelected, pcrSelected, blockedAtEL3, el2Sites, el2ChecksGcs,
    el2At, hostBits, hcrxAvailable, hasEL2, hasEL3, nonSecure, secureEL2, secureEL2Allowed,
    featureAt_congr f, Register.GCSCRE0_EL1, Register.SCR_EL3, Register.HCR_EL2, Regs.ref_BitVec_64,
    scr, hcr, gcs] <;> rfl

theorem gcsRunAgree {ls : List Loc} {r t : Regs}
    (mem : ∀ l ∈ gcsGateReads, l ∈ ls) (h : Agree ls r t) :
    gcsPushAt r = gcsPushAt t := by
  obtain ⟨f, scr, hcr, hcrx, gcs⟩ := gcsAgree mem h
  simp only [gcsPushAt, gcsSelected, pcrSelected, blockedAtEL3, el2ChecksGcs,
    el2At, hostBits, hcrxAvailable, hasEL2, hasEL3, nonSecure, secureEL2, secureEL2Allowed,
    featureAt_congr f, Register.GCSCRE0_EL1, Register.SCR_EL3, Register.HCR_EL2, Register.HCRX_EL2,
    Regs.ref_BitVec_64, scr, hcr, hcrx, gcs] <;> rfl

theorem pcrSelected_run (s : State) : GCSPCRSelected EL0 s = .ok (pcrSelected s.regs) s := by
  rfl

-- CORE: exact call-push decision and choice advances for an AArch64 EL0 link.
theorem gcsPushPlan (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    gcsPushGuard s = .ok (gcsPushAt s.regs) (BtiStep.bumpsState (gcsPushSites s.regs) s) := by
  have hA := usingAArch32_run s cfg.aarch64 cfg.aa64el0
  have h3 := haveEL3_eq s.regs cfg.noAArch32Above
  let u := BtiStep.bumpsState (el2Sites s.regs) s
  have he : EL2Enabled () s = .ok (el2At s.regs) u := el2Plan s cfg
  have hu : u.regs = s.regs := BtiStep.bumpsState_regs _ _
  have huCfg : ReadyBtiStep.ExecutionConfig u.regs := hu ▸ cfg
  have hx := hcrxPlan u huCfg
  rw [hu] at hx
  have hp := pcrSelected_run u
  rw [hu] at hp
  have hel : s.regs.PSTATE.EL = EL0 := cfg.el0
  by_cases hG : featureAt s.regs .FEAT_GCS = true
  · by_cases hPCR : pcrSelected s.regs = true
    · simp only [gcsPushGuard, HaveGCS, feature_run, bind, EStateM.bind, hG, ↓reduceIte,
        PreSail.readReg_apply, Register.PSTATE_get, hel, GCSPCREnabled, pcrSelected_run, hPCR, GCSEnabled, hA,
        Bool.false_eq_true, Regime.pure_apply, sail_ite_apply, haveEL_run, h3]
      -- Normalize the two architectural EL gates before comparing with the plan.
      dsimp only [gcsPushAt, gcsPushSites, gcsSelected, hG, hPCR, Bool.and_self]
      simp (config := {decide := true}) only [EL0, EL1, EL3, BitVec.reduceBEq,
        bne_iff_ne, ne_eq, Bool.true_and, Bool.and_true, Bool.or_true, Bool.or_false,
        Bool.not_false, Bool.not_true, ↓reduceIte, Regime.pure_apply, sail_ite_apply]
      have hAppend (xs ys : List Nat) :
          BtiStep.bumpsState (xs ++ ys) s = BtiStep.bumpsState ys (BtiStep.bumpsState xs s) :=
        List.foldl_append
      have hEmpty : BtiStep.bumpsState [] s = s := rfl
      have hFold (xs : List Nat) :
          (List.foldl (fun s k => bumpState k s) u xs).regs = s.regs :=
        (BtiStep.bumpsState_regs xs u).trans hu
      cases hGc : (_get_HCRX_EL2_Type_GCSEn (s.regs.bank_BitVec_64 .HCRX_EL2) == 0#1) <;>
      cases hHas : hasEL3 s.regs <;>
        cases hBlock : (_get_SCR_EL3_Type_GCSEn (s.regs.bank_BitVec_64 .SCR_EL3) == 0#1) <;>
        simp [blockedAtEL3, hHas, hBlock, hG, hPCR, Register.SCR_EL3, Regs.ref_BitVec_64, he,
          el2ChecksGcs, hu, sail_ite_apply, Regime.pure_apply, hx, hp, hAppend, hEmpty]
      all_goals
        cases hEl2 : el2At s.regs
        · first | rfl | simp [hEl2, hp, hPCR, hu] <;> rfl
        · rcases AddSubImm.bit1_cases (_get_HCR_EL2_Type_TGE (s.regs.bank_BitVec_64 .HCR_EL2)) with hTge | hTge <;>
            rcases AddSubImm.bit1_cases (_get_HCR_EL2_Type_E2H (s.regs.bank_BitVec_64 .HCR_EL2)) with hE2h | hE2h <;>
            cases hHcx : hcrxAvailable s.regs <;>
            (try simp (config := {decide := true}) [hEl2, hostBits, hTge, hE2h, hHcx, hx, hp, hPCR,
              Register.HCR_EL2, Register.HCRX_EL2, Regs.ref_BitVec_64, pcrSelected_run,
              BtiStep.bumpsState_regs, hGc, hFold, hu]) <;> rfl
    · simp [gcsPushGuard, HaveGCS, feature_run, hG, GCSPCREnabled, pcrSelected_run,
        PreSail.readReg_apply, Register.PSTATE_get, hel, hPCR, gcsPushAt, gcsPushSites, gcsSelected,
        bind, EStateM.bind, Regime.pure_apply, BtiStep.bumpsState]
  · simp [gcsPushGuard, HaveGCS, feature_run, hG, gcsPushAt, gcsPushSites, gcsSelected,
      bind, EStateM.bind, Regime.pure_apply, BtiStep.bumpsState]


end IsaWitness.Std.Forms.Branch
