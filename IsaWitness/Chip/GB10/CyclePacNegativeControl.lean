/- SPDX-License-Identifier: Apache-2.0 -/
module
import all Std.Data.ExtDHashMap.Basic
public import ArmFull
import all ArmFull
import all Std.Data.ExtHashMap.Basic
public import IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Chip.GB10.PacAuthKeyLiveness
import all IsaWitness.Chip.GB10.PacAuthLiveness
import all IsaWitness.Chip.GB10.ReleaseWalkFields
public import IsaWitness.Std.Forms.System.PacHint
import all IsaWitness.Std.Forms.System.PacHint
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleFormPremises
import all IsaWitness.Std.UserView.Leak.Internal.LeakKey
import all IsaWitness.Std.UserView.Decode.Forms.Internal.PacAuthCore
import all IsaWitness.Std.Arch.Translate.Internal.Draws
import all IsaWitness.Chip.GB10.CyclePacNegFrames.F01
import all IsaWitness.Chip.GB10.CyclePacNegFrames.F02
import all IsaWitness.Chip.GB10.CyclePacNegFrames.F03
import all IsaWitness.Chip.GB10.CyclePacNegFrames.F04
import all IsaWitness.Chip.GB10.CyclePacNegFrames.F05
import all IsaWitness.Chip.GB10.CyclePacNegFrames.F06
import all IsaWitness.Chip.GB10.CyclePacNegFrames.F07
import all IsaWitness.Chip.GB10.CyclePacNegFrames.F08
import Sail.AbstractRealRat

namespace IsaWitness.Chip.GB10

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Leak IsaWitness.Std.Forms.System IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Std.UserView
open IsaWitness.Std.Translate.Proof IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 3000000

public def c1253 (s : State) : Nat := s.choiceOcc.getD 1253 0

private theorem draw_c1253_kept (site : Nat) (s : State) (h : site ≠ 1253) :
    c1253 (bumpState site s) = c1253 s := by
  have e : (site == 1253) = false := beq_eq_false_iff_ne.mpr h
  simp [c1253, bumpState, Std.ExtHashMap.getD_insert, e]

private theorem decodeTG0_c1253 (raw : BitVec 2) (s : State) :
    ∃ tgx, AArch64_S1DecodeTG0 raw s = .ok tgx (bumpState 1253 s) := by
  let t := bumpState 1253 s
  have sampled : ∃ value, (do let label ← PreSail.occLabel 1253; undefined_TGx label ()) s =
      .ok value t := ⟨_, rfl⟩
  obtain ⟨seed, ran⟩ := sampled
  obtain ⟨fallback, fallbackRan⟩ : ∃ raw, __IMPDEF_bits 2 "TG0 encoded granule size" t = .ok raw t := ⟨_, rfl⟩
  let adjusted := if raw == 3#2 then fallback else raw
  let decode (b : BitVec 2) := match b with
    | 0#2 => TGx.TGx_4KB
    | 1#2 => TGx.TGx_64KB
    | 2#2 => TGx.TGx_16KB
    | _ => seed
  have chooseInput :
      (if raw == 3#2 then __IMPDEF_bits 2 "TG0 encoded granule size" else pure raw) t =
        .ok adjusted t := by
    unfold adjusted
    split <;> simp only [fallbackRan, pure_apply]
  obtain ⟨supported, test⟩ : ∃ yes, AArch64_HaveS1TG (decode adjusted) t = .ok yes t := by
    cases decode adjusted <;> exact ⟨_, rfl⟩
  let final :=
    if supported then decode adjusted
    else match fallback with
      | 0#2 => TGx.TGx_4KB
      | 1#2 => TGx.TGx_64KB
      | 2#2 => TGx.TGx_16KB
      | _ => decode adjusted
  refine ⟨final, ?_⟩
  unfold AArch64_S1DecodeTG0
  simp only [Regime.bind_okS ran, Regime.bind_okS chooseInput]
  change (AArch64_HaveS1TG (decode adjusted) >>= _) t = .ok final t
  rw [Regime.bind_okS test]
  cases supported <;> simp only [final, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Regime.bind_okS fallbackRan, pure_apply]
  all_goals rcases bit2_cases fallback with rfl | rfl | rfl | rfl <;> rfl

private theorem decodeTG1_c1253 (raw : BitVec 2) (s : State) :
    ∃ tgx, AArch64_S1DecodeTG1 raw s = .ok tgx (bumpState 1254 s) := by
  let t := bumpState 1254 s
  have sampled : ∃ value, (do let label ← PreSail.occLabel 1254; undefined_TGx label ()) s =
      .ok value t := ⟨_, rfl⟩
  obtain ⟨seed, ran⟩ := sampled
  obtain ⟨fallback, fallbackRan⟩ : ∃ raw, __IMPDEF_bits 2 "TG1 encoded granule size" t = .ok raw t := ⟨_, rfl⟩
  let adjusted := if raw == 0#2 then fallback else raw
  let decode (b : BitVec 2) := match b with
    | 2#2 => TGx.TGx_4KB
    | 3#2 => TGx.TGx_64KB
    | 1#2 => TGx.TGx_16KB
    | _ => seed
  have chooseInput :
      (if raw == 0#2 then __IMPDEF_bits 2 "TG1 encoded granule size" else pure raw) t =
        .ok adjusted t := by
    unfold adjusted
    split <;> simp only [fallbackRan, pure_apply]
  obtain ⟨supported, test⟩ : ∃ yes, AArch64_HaveS1TG (decode adjusted) t = .ok yes t := by
    cases decode adjusted <;> exact ⟨_, rfl⟩
  let final :=
    if supported then decode adjusted
    else match fallback with
      | 2#2 => TGx.TGx_4KB
      | 3#2 => TGx.TGx_64KB
      | 1#2 => TGx.TGx_16KB
      | _ => decode adjusted
  refine ⟨final, ?_⟩
  unfold AArch64_S1DecodeTG1
  simp only [Regime.bind_okS ran, Regime.bind_okS chooseInput]
  change (AArch64_HaveS1TG (decode adjusted) >>= _) t = .ok final t
  rw [Regime.bind_okS test]
  cases supported <;> simp only [final, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Regime.bind_okS fallbackRan, pure_apply]
  all_goals rcases bit2_cases fallback with rfl | rfl | rfl | rfl <;> rfl

private theorem hostWalk_c1253 (range : VARange) (s : State)
    (matched : MatchesChipFull gb10 s.regs)
    (lo : _get_TCR_EL2_Type_T0SZ (Register.TCR_EL2.get s.regs) = 16#6)
    (hi : _get_TCR_EL2_Type_T1SZ (Register.TCR_EL2.get s.regs) = 16#6) :
    ∃ wp t, AArch64_S1TTWParamsEL20 .SS_NonSecure range s = .ok wp t ∧
      t.regs = s.regs ∧ wp.txsz = 16#6 ∧ wp.d128 = 0#1 ∧
      c1253 t = match range with | .VARange_LOWER => c1253 s + 1 | .VARange_UPPER => c1253 s := by
  let first := bumpState 1267 s
  have drawn : ∃ value, (do let label ← PreSail.occLabel 1267; undefined_S1TTWParams label ()) s =
      .ok value first := ⟨_, rfl⟩
  obtain ⟨_, seeded⟩ := drawn
  have allFeat (r : Regs) (same : r = s.regs) (f : Feature) (b : Bool)
      (observed : gb10.commonFeature f = some b) : featureAt r f = b := by
    rw [same]
    exact featureAt_of_commonFeature (matchesChip_of_full matched) observed
  have level (t : State) (same : t.regs = s.regs) : HaveEL EL3 t = .ok true t := by
    rw [IsaWitness.Std.Regime.haveEL_run]
    have el3 := allFeat t.regs same .FEAT_AA64EL3 true (by decide)
    simp only [Regime.haveEL, EL0, EL1, EL2, EL3, BitVec.reduceBEq, Bool.false_or, Bool.false_eq_true,
      ↓reduceIte, el3, Bool.true_or]
  obtain ⟨tg0, got0⟩ := decodeTG0_c1253 (_get_TCR_EL2_Type_TG0 (Register.TCR_EL2.get first.regs)) first
  obtain ⟨tg1, got1⟩ := decodeTG1_c1253 (_get_TCR_EL2_Type_TG1 (Register.TCR_EL2.get first.regs)) first
  have regimen (f : Feature) (b : Bool) (observed : gb10.commonFeature f = some b) (t : State)
      (same : t.regs = s.regs) : IsFeatureImplemented f t = .ok b t := by
    rw [feature_run, allFeat _ same f b observed]
  have f0 : first.regs = s.regs := rfl
  have Have128BitDescriptorExtAt (t : State) (eq : t.regs = s.regs) : Have128BitDescriptorExt () t = .ok false t :=
    regimen .FEAT_D128 false (by decide) t eq
  have HaveAIEExtAt (t : State) (eq : t.regs = s.regs) : HaveAIEExt () t = .ok false t :=
    regimen .FEAT_AIE false (by decide) t eq
  have HaveSVEAt (t : State) (eq : t.regs = s.regs) : HaveSVE () t = .ok true t :=
    regimen .FEAT_SVE true (by decide) t eq
  have HavePACExtAt (t : State) (eq : t.regs = s.regs) : HavePACExt () t = .ok true t :=
    regimen .FEAT_PAuth true (by decide) t eq
  have HaveE0PDExtAt (t : State) (eq : t.regs = s.regs) : HaveE0PDExt () t = .ok true t :=
    regimen .FEAT_E0PD true (by decide) t eq
  have AArch64_HaveHPDExtAt (t : State) (eq : t.regs = s.regs) : AArch64_HaveHPDExt () t = .ok true t :=
    regimen .FEAT_HPDS true (by decide) t eq
  have HaveMTE4ExtAt (t : State) (eq : t.regs = s.regs) : HaveMTE4Ext () t = .ok false t :=
    regimen .FEAT_MTE4 false (by decide) t eq
  have HaveRMEAt (t : State) (eq : t.regs = s.regs) : HaveRME () t = .ok false t :=
    regimen .FEAT_RME false (by decide) t eq
  have HaveTrapLoadStoreMultipleDeviceExtAt (t : State) (eq : t.regs = s.regs) : HaveTrapLoadStoreMultipleDeviceExt () t = .ok false t :=
    regimen .FEAT_LSMAOC false (by decide) t eq
  have HaveFeatCMOWAt (t : State) (eq : t.regs = s.regs) : HaveFeatCMOW () t = .ok false t :=
    regimen .FEAT_CMOW false (by decide) t eq
  have HaveAccessFlagUpdateExtAt (t : State) (eq : t.regs = s.regs) : HaveAccessFlagUpdateExt () t = .ok true t :=
    regimen .FEAT_HAFDBS true (by decide) t eq
  have HaveDirtyBitModifierExtAt (t : State) (eq : t.regs = s.regs) : HaveDirtyBitModifierExt () t = .ok true t :=
    regimen .FEAT_HAFDBS true (by decide) t eq
  have Have52BitIPAAndPASpaceExtAt (t : State) (eq : t.regs = s.regs) : Have52BitIPAAndPASpaceExt () t = .ok false t :=
    regimen .FEAT_LPA2 false (by decide) t eq
  have HaveS1PIExtAt (t : State) (eq : t.regs = s.regs) : HaveS1PIExt () t = .ok false t :=
    regimen .FEAT_S1PIE false (by decide) t eq
  have HavePAN3ExtAt (t : State) (eq : t.regs = s.regs) : HavePAN3Ext () t = .ok true t :=
    regimen .FEAT_PAN3 true (by decide) t eq
  have HaveTHExtAt (t : State) (eq : t.regs = s.regs) : HaveTHExt () t = .ok false t :=
    regimen .FEAT_THE false (by decide) t eq
  have HaveAccessFlagUpdateForTableExtAt (t : State) (eq : t.regs = s.regs) : HaveAccessFlagUpdateForTableExt () t = .ok false t :=
    regimen .FEAT_HAFT false (by decide) t eq
  have HaveFeatMECAt (t : State) (eq : t.regs = s.regs) : HaveFeatMEC () t = .ok false t :=
    regimen .FEAT_MEC false (by decide) t eq
  have readBind {α β : Type} (reg : RegisterRef Regs α) (rest : α → SailM β) (t : State) :
      (readReg reg >>= rest) t = rest (reg.get t.regs) t := rfl
  change Runs (AArch64_S1TTWParamsEL20 .SS_NonSecure range) s
    (fun wp t => t.regs = s.regs ∧ wp.txsz = 16#6 ∧ wp.d128 = 0#1 ∧
      c1253 t = match range with | .VARange_LOWER => c1253 s + 1 | .VARange_UPPER => c1253 s)
  unfold AArch64_S1TTWParamsEL20
  refine Runs.bind ⟨_, first, seeded, ?_⟩
  simp only [bind_assoc]
  refine Runs.bind ⟨false, first, Have128BitDescriptorExtAt first f0, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  refine Runs.bind (Runs.mono (P := fun wp t =>
    t.regs = s.regs ∧ wp.txsz = 16#6 ∧ wp.d128 = 0#1 ∧
    c1253 t = match range with | .VARange_LOWER => c1253 s + 1 | .VARange_UPPER => c1253 s) ?_ ?_)
  · rw [f0] at got0 got1
    unfold Runs
    cases range
    · have lRegs : (bumpState 1253 first).regs = s.regs := rfl
      simp only [show (VARange.VARange_LOWER == .VARange_LOWER) = true from rfl,
        Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind, readBind, f0, lRegs,
        Regime.bind_okS got0, Regime.bind_okS (HaveSVEAt _ lRegs), Regime.bind_okS (HavePACExtAt _ lRegs),
        Regime.bind_okS (HaveE0PDExtAt _ lRegs), Regime.bind_okS (AArch64_HaveHPDExtAt _ lRegs),
        Regime.bind_okS (HaveMTE4ExtAt _ lRegs), BitVec.reduceBEq, pure_apply]
      refine ⟨_, bumpState 1253 first, rfl, lRegs, lo, rfl, ?_⟩
      simp (config := {decide := true}) only [first, c1253, bumpState, Std.ExtHashMap.getD_insert, ↓reduceIte]
    · have uRegs : (bumpState 1254 first).regs = s.regs := rfl
      simp only [show (VARange.VARange_UPPER == .VARange_LOWER) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind, readBind, f0, uRegs,
        Regime.bind_okS got1, Regime.bind_okS (HaveSVEAt _ uRegs), Regime.bind_okS (HavePACExtAt _ uRegs),
        Regime.bind_okS (HaveE0PDExtAt _ uRegs), Regime.bind_okS (AArch64_HaveHPDExtAt _ uRegs),
        Regime.bind_okS (HaveMTE4ExtAt _ uRegs), BitVec.reduceBEq, pure_apply]
      refine ⟨_, bumpState 1254 first, rfl, uRegs, hi, rfl, ?_⟩
      simp (config := {decide := true}) only [first, c1253, bumpState, Std.ExtHashMap.getD_insert, ↓reduceIte]
  · intro wp t ⟨regs, addressSize, descriptorSize, hcnt⟩
    unfold Runs
    have noIPA : (do
      if (wp.tgx == TGx.TGx_4KB) || (wp.tgx == TGx.TGx_16KB) then
        Have52BitIPAAndPASpaceExt ()
      else pure false : SailM Bool) t = .ok false t := by
      split <;> first | exact Have52BitIPAAndPASpaceExtAt _ regs | rfl
    simp only [bind_assoc, pure_bind, readBind,
      Regime.bind_okS (HaveAIEExtAt _ regs), Regime.bind_okS (level _ regs),
      Regime.bind_okS (HaveRMEAt _ regs), Regime.bind_okS (HaveTrapLoadStoreMultipleDeviceExtAt _ regs),
      Regime.bind_okS (HaveFeatCMOWAt _ regs), Regime.bind_okS (HaveAccessFlagUpdateExtAt _ regs),
      Regime.bind_okS (HaveDirtyBitModifierExtAt _ regs), Regime.bind_okS noIPA,
      Regime.bind_okS (HaveS1PIExtAt _ regs), Regime.bind_okS (HavePAN3ExtAt _ regs),
      Regime.bind_okS (HaveTHExtAt _ regs), Regime.bind_okS (HaveAccessFlagUpdateForTableExtAt _ regs),
      Regime.bind_okS (HaveFeatMECAt _ regs), descriptorSize, BitVec.reduceBEq,
      Bool.not_false, Bool.false_eq_true, Bool.false_and, ↓reduceIte, pure_apply]
    exact ⟨_, t, rfl, regs, addressSize, rfl, hcnt⟩

private theorem bottomPACBit_c1253 (top : BitVec 1) (s : State)
    (user : Debug.UserCtx s) (shape : VheWitnessShape s)
    (t1sz : vheKernelTcrT1sz.holds (Register.TCR_EL2.get s.regs))
    (ns : NonSecureCycle s.regs) :
    ∃ c, CalculateBottomPACBit top s = .ok 48 c ∧ c.regs = s.regs ∧
      c1253 c = if top == 0#1 then c1253 s + 1 else c1253 s := by
  obtain ⟨host, field0, field1⟩ := vheHostTxsz shape t1sz
  obtain ⟨c, hbot, hregs⟩ := gb10_bottomPACBit_48 top s user shape t1sz ns
  refine ⟨c, hbot, hregs, ?_⟩
  unfold CalculateBottomPACBit at hbot
  have hps : readReg Register.PSTATE s = .ok s.regs.PSTATE s := rfl
  rw [Regime.bind_okS hps] at hbot
  obtain ⟨u1, h1, hu1⟩ := gb10_translationRegime_vhe s user ns host
  have h1' : TranslationRegime s.regs.PSTATE.EL s = .ok .Regime_EL20 u1 := by rw [user.el0]; exact h1
  rw [Regime.bind_okS h1'] at hbot
  obtain ⟨u2, h2, hu2⟩ := gb10_currentSecurity_el0_nonSecure u1 (userCtx_congr user hu1) (hu1.symm ▸ ns)
  rw [Regime.bind_okS h2] at hbot
  have hc1 : c1253 u1 = c1253 s := c1253_regime _ _ _ _ h1'
  have hc2 : c1253 u2 = c1253 s := (c1253_sec () _ _ _ h2).trans hc1
  obtain ⟨_, d1⟩ : ∃ v, (do let l ← PreSail.occLabel 1274; undefined_S1TTWParams l ()) u2 = .ok v (bumpState 1274 u2) := ⟨_, rfl⟩
  have hu2s : u2.regs = s.regs := hu2.trans hu1
  obtain ⟨wp, u3, h3, hu3, htx0, hd128, hc3⟩ := hostWalk_c1253
    (AArch64_GetVARange (BitVec.replicateBits top 64)) (bumpState 1274 u2)
    (hu2s.symm ▸ shape.hardware.full) (hu2s.symm ▸ field0) (hu2s.symm ▸ field1)
  have hget : AArch64_GetS1TTWParams .Regime_EL20 .SS_NonSecure (BitVec.replicateBits top 64) u2 = .ok wp u3 := by
    simp only [AArch64_GetS1TTWParams, Regime.bind_okS d1]; exact h3
  rw [Regime.bind_okS hget] at hbot
  cases heff : AArch64_PACEffectiveTxSZ .Regime_EL20 wp u3 with
  | error e u => simp only [Bind.bind, EStateM.bind, heff] at hbot; cases hbot
  | ok eff u4 =>
    rw [Regime.bind_okS heff] at hbot
    simp only [pure_apply] at hbot
    obtain ⟨_, rfl⟩ := EStateM.Result.ok.inj hbot
    have hc4 : c1253 u4 = c1253 u3 := c1253_paceff .Regime_EL20 wp u3 eff u4 heff
    rw [hc4, hc3, draw_c1253_kept 1274 u2 (by decide), hc2]
    rcases Forms.AddSubImm.bit1_cases top with rfl | rfl
    · have hv : AArch64_GetVARange (BitVec.replicateBits 0#1 64) = .VARange_LOWER := rfl
      rw [hv]; rfl
    · have hv : AArch64_GetVARange (BitVec.replicateBits 1#1 64) = .VARange_UPPER := rfl
      rw [hv]; rfl

private theorem pacEl0Controls_c1253 (readEL1 readEL2 : BitVec 64 → BitVec 1) (s : State)
    (user : Debug.UserCtx s) (shape : VheWitnessShape s) (ns : NonSecureCycle s.regs) :
    ∃ after, pacEl0Controls readEL1 readEL2 s =
      .ok (readEL2 (Register.SCTLR_EL2.get s.regs), false,
        _get_SCR_EL3_Type_API (Register.SCR_EL3.get s.regs) == 0#1) after ∧
      after.regs = s.regs ∧ c1253 after = c1253 s := by
  obtain ⟨stage, after, el2, regMode, secondLevel, afterRegs, stageRegs⟩ := frontFacts s user shape ns
  have level3 : HaveEL EL3 after = .ok true after := by
    rw [IsaWitness.Std.Regime.haveEL_run, afterRegs, ns.2.1]
  have tgeBit : (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) == 0#1) = false := by
    rw [shape.hcr]; decide
  have e2hBit : (_get_HCR_EL2_Type_E2H (Register.HCR_EL2.get s.regs) == 0#1) = false := by
    rw [shape.hcr]; decide
  have apiBit : (_get_HCR_EL2_Type_API (Register.HCR_EL2.get s.regs) == 0#1) = true := by
    rw [shape.hcr]; decide
  refine ⟨after, ?_, afterRegs, (c1253_el2enabled () stage el2 after secondLevel).trans (c1253_s1regime () s EL2 stage regMode)⟩
  unfold pacEl0Controls
  cases el2 <;>
    simp only [bind_assoc, pure_bind, Regime.bind_okS regMode, show (EL2 == EL1) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, readBind, stageRegs, afterRegs, Regime.bind_okS secondLevel,
      apiBit, tgeBit, e2hBit, Regime.bind_okS level3, pure_apply]

private def FramedAuth (P E : State → Prop) (action : SailM (BitVec 64)) (s : State) : Prop :=
  ∃ t, (∃ v, action s = .ok v t ∧ P t) ∨
    (action s = .error (.User (.Error_ExceptionTaken ())) t ∧ E t)

private theorem framedAuth_bind {α : Type} {a : SailM α} {tail : α → SailM (BitVec 64)} {s t : State}
    {P E : State → Prop} {v : α} (head : a s = .ok v t) (next : FramedAuth P E (tail v) t) :
    FramedAuth P E (a >>= tail) s := by
  obtain ⟨final, observed⟩ := next
  exact ⟨final, by rw [Regime.bind_okS head]; exact observed⟩

private theorem framedAuth_after {P E W : State → Prop} {action : SailM (BitVec 64)}
    {tail : BitVec 64 → SailM (BitVec 64)} {s : State}
    (head : ∃ value t, action s = .ok value t ∧ W t)
    (next : ∀ value t, W t → FramedAuth P E (tail value) t) : FramedAuth P E (action >>= tail) s := by
  obtain ⟨value, t, observed, state⟩ := head
  exact framedAuth_bind observed (next value t state)

private theorem auth_instr_c1253 {E : State → Prop} (ptr modifier : BitVec 64) (key : BitVec 128) (keyNumber : BitVec 1) (s : State)
    (user : Debug.UserCtx s) (expected : Nat)
    (noImp : featureAt s.regs .FEAT_PACIMP = false) (qarma3 : featureAt s.regs .FEAT_PACQARMA3 = true)
    (enhanced : featureAt s.regs .FEAT_PAuth2 = true) (fpac : featureAt s.regs .FEAT_FPACCOMBINE = true)
    (tbi : BitVec 1) (a b c : State)
    (readTbi : EffectiveTBI ptr true EL0 (bumpState 1295 (bumpState 1294 (bumpState 1293 s))) = .ok tbi a)
    (regA : a.regs = s.regs)
    (readMtx : EffectiveMTX ptr true EL0 a = .ok 0#1 b)
    (readBottom : CalculateBottomPACBit
      (BitVec.setWidth 1 (BitVec.join1 [BitVec.access ptr 55])) b = .ok 48 c)
    (regC : c.regs = s.regs) (obsC : c1253 c = expected)
    (fail : ∀ t, Register.RC.set (Register.RC.get s.regs) t.regs = s.regs →
      ∃ out, AArch64_PACFailException ((0#1) +++ keyNumber) t = .error (.User (.Error_ExceptionTaken ())) out ∧ E out) :
    ∃ final, (∃ value, Auth ptr modifier key false keyNumber false s = .ok value final ∧
      c1253 final = expected) ∨
      (Auth ptr modifier key false keyNumber false s = .error (.User (.Error_ExceptionTaken ())) final ∧ E final) := by
  let P := fun t : State => Register.RC.set (Register.RC.get s.regs) t.regs = s.regs ∧ c1253 t = expected
  have main : FramedAuth P E (Auth ptr modifier key false keyNumber false) s := by
    unfold Auth
    obtain ⟨_, draw0⟩ := authDraw 1293 64 s
    refine framedAuth_bind draw0 ?_
    obtain ⟨_, draw1⟩ := authDraw 1294 64 (bumpState 1293 s)
    refine framedAuth_bind draw1 ?_
    obtain ⟨_, draw2⟩ := authDraw 1295 2 (bumpState 1294 (bumpState 1293 s))
    refine framedAuth_bind draw2 ?_
    let initial := bumpState 1295 (bumpState 1294 (bumpState 1293 s))
    have level : readReg Register.PSTATE initial = .ok s.regs.PSTATE initial := rfl
    refine framedAuth_bind level ?_
    have tbiAt : EffectiveTBI ptr (! false) s.regs.PSTATE.EL initial = .ok tbi a := by rw [user.el0]; exact readTbi
    refine framedAuth_bind tbiAt ?_
    have pstate : readReg Register.PSTATE a = .ok s.regs.PSTATE a := by rw [← regA]; rfl
    refine framedAuth_bind pstate ?_
    have mtxAt : EffectiveMTX ptr (! false) s.regs.PSTATE.EL a = .ok 0#1 b := by rw [user.el0]; exact readMtx
    refine framedAuth_bind mtxAt ?_
    refine framedAuth_bind readBottom ?_
    have compute (original : BitVec 64) : ∃ value t,
        ComputePAC original modifier (Sail.BitVec.extractLsb key 127 64) (Sail.BitVec.extractLsb key 63 0)
          false c = .ok value t ∧ P t := by
      rw [computePAC_auth_qarma3 _ _ _ _ c (regC.symm ▸ noImp) (regC.symm ▸ qarma3)]
      obtain ⟨value, t, ran⟩ := computePACQARMA3_returns original modifier _ _ c
      have framed := (computePACQARMA3_frame _ _ _ _ value c t ran).1
      rw [regC] at framed
      exact ⟨value, t, ran, framed, (c1253_qarma original modifier _ _ c value t ran).trans obsC⟩
    have next {value : BitVec 64} (t : State) (restored : P t)
        (failed : Bool) : FramedAuth P E
          ((if failed then AArch64_PACFailException (0#1 +++ keyNumber) else pure ()) >>= fun _ => pure value) t := by
      cases failed
      · exact ⟨t, Or.inl ⟨value, rfl, restored⟩⟩
      · obtain ⟨endState, err, kept⟩ := fail t restored.1
        exact ⟨endState, Or.inr ⟨by simp only [↓reduceIte, bind, EStateM.bind, err], kept⟩⟩
    have readEnhanced (t : State) (h : Register.RC.set (Register.RC.get s.regs) t.regs = s.regs) :
        HaveEnhancedPAC2 () t = .ok true t := by
      have feat : featureAt t.regs .FEAT_PAuth2 = true :=
        (congrArg (fun r => featureAt r .FEAT_PAuth2) h).trans enhanced
      simp only [HaveEnhancedPAC2, feature_run, feat]
    have readFpac (t : State) (h : Register.RC.set (Register.RC.get s.regs) t.regs = s.regs) :
        HaveFPACCombined () t = .ok true t := by
      have feat : featureAt t.regs .FEAT_FPACCOMBINE = true :=
        (congrArg (fun r => featureAt r .FEAT_FPACCOMBINE) h).trans fpac
      simp only [HaveFPACCombined, feature_run, feat]
    cases top : (tbi == 1#1)
    all_goals
      simp (config := {decide := true}) only [↓reduceIte,
        ArmFull.assert, PreSail.assert, pure_bind, bind_assoc]
    all_goals
      refine framedAuth_after (compute _) fun value t restored => ?_
      refine framedAuth_bind (readEnhanced t restored.1) ?_
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine framedAuth_bind (readFpac t restored.1) ?_
      simp only [↓reduceIte]
      exact next t restored _
  obtain ⟨final, ⟨v, hv, _, hcf⟩ | ⟨herr, he⟩⟩ := main
  · exact ⟨final, Or.inl ⟨v, hv, hcf⟩⟩
  · exact ⟨final, Or.inr ⟨herr, he⟩⟩

public noncomputable def pacNegBase : State :=
  let s := vheWitness (-1)
  let ctl := Register.SCTLR_EL2.get s.regs ||| (3#64 <<< 30)
  {s with regs := Register.SCTLR_EL2.set ctl s.regs}

public noncomputable def pacNegWithPointer (ptr : BitVec 64) : State :=
  {pacNegBase with regs := {pacNegBase.regs with gpr := pacNegBase.regs.gpr.set 30 ptr (by decide)}}

public def pacNegSignedInput (upper : Bool) : BitVec 64 :=
  if upper then 0x2aeb000000000000#64 else 0x0050000000000000#64

public noncomputable def pacNegEntered (see : Int) (ptr : BitVec 64) : State :=
  {pacNegWithPointer ptr with regs := Register.SEE.set see (pacNegWithPointer ptr).regs}

private theorem base_sctlr_val : Register.SCTLR_EL2.get pacNegBase.regs = (vheSctlr ||| (3#64 <<< 30)) := rfl
private theorem base_sctlr : vheSctlrMask.holds (Register.SCTLR_EL2.get pacNegBase.regs) := by
  rw [base_sctlr_val]; decide
private theorem base_enIA : _get_SCTLR_EL2_Type_EnIA (Register.SCTLR_EL2.get pacNegBase.regs) = 1#1 := by
  rw [base_sctlr_val]; decide
private theorem base_enIB : _get_SCTLR_EL2_Type_EnIB (Register.SCTLR_EL2.get pacNegBase.regs) = 1#1 := by
  rw [base_sctlr_val]; decide
private theorem base_api : (_get_SCR_EL3_Type_API (Register.SCR_EL3.get pacNegBase.regs) == 0#1) = false := by
  change (_get_SCR_EL3_Type_API 0x30501#64 == 0#1) = false; decide

private theorem entered_matches (see : Int) (ptr : BitVec 64) : MatchesChipCensus gb10 (pacNegEntered see ptr).regs := by
  refine ⟨witnessPe, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro bits h; cases h; change (⟨0xffffffffffffffff#64, 0x410fd871#64⟩ : RegisterBits 64).holds 0x410fd871#64; decide
  · intro bits h; cases h; change (⟨0xffffffffffffffff#64, 1#64⟩ : RegisterBits 64).holds 1#64; decide
  · intro f v h; change witnessCore.implemented f = some v at h
    change featureAt (vheWitness (-1)).regs f = v; rw [witnessFeature, h]; rfl
  · intro n h; cases h; rfl
  · intro n h; cases h
  · intro n h; cases h; rfl
  · intro counts h; cases h; exact ⟨6, by simp, rfl⟩
  · intro counts h; cases h; exact ⟨Or.inr rfl, Or.inr rfl, Or.inr rfl⟩
  · intro bs h; cases h; rfl

private theorem entered_shape (see : Int) (ptr : BitVec 64) : VheWitnessShape (pacNegEntered see ptr) where
  hardware := entered_matches see ptr
  hcr := rfl
  tcr := by change vheTcrMask.holds vheTcr; decide
  sctlr := base_sctlr
  mair := rfl
  scr := by
    intro bits given; cases given
    change (⟨0x4000000000040403#64, 0x401#64⟩ : RegisterBits 64).holds 0x30501#64; decide

private theorem entered_user (see : Int) (ptr : BitVec 64) : Debug.UserCtx (pacNegEntered see ptr) := by
  have cfg := gb10_discharges_L1 (vheWitnessMatches (-1)) (vheWitnessMairReady (-1))
  have ur := cfg.userReady .«b_uncond_aarch64_instrs_branch_unconditional_immediate» rfl rfl (by decide) (by intro _ h; cases h)
  exact ⟨ur.el0, ur.aarch64, ur.noAArch32Above, ur.securityEncoding, ur.aa64el0, (by change (0 : Int) ≤ 6 ∧ (6 : Int) ≤ 31; decide)⟩

private theorem entered_t1sz (see : Int) (ptr : BitVec 64) :
    vheKernelTcrT1sz.holds (Register.TCR_EL2.get (pacNegEntered see ptr).regs) := vheWitnessTcrT1sz (-1)

public theorem authKey_c1253 (keyA : Bool) (upper : Bool) :
    let see := if keyA then Autia.form.seeIndex else Autib.form.seeIndex
    let ptr := pacNegSignedInput upper
    let action := if keyA then AuthIA ptr 0#64 false else AuthIB ptr 0#64 false
    ∃ final, (∃ value, action (pacNegEntered see ptr) = .ok value final ∧
      c1253 final = if upper then c1253 pacNegBase else c1253 pacNegBase + 1) ∨
      action (pacNegEntered see ptr) = .error (.User (.Error_ExceptionTaken ())) final := by
  intro see ptr action
  have hshape := entered_shape see ptr
  have huser := entered_user see ptr
  have ht1sz := entered_t1sz see ptr
  have hns : NonSecureCycle (pacNegEntered see ptr).regs := by
    have hf := matchesChip_of_full hshape.hardware.full
    refine ⟨featureAt_of_commonFeature hf (f := .FEAT_RME) (by decide), ?_, hshape.nonSecure⟩
    have el3 := featureAt_of_commonFeature hf (f := .FEAT_AA64EL3) (v := true) (by decide)
    simp only [Regime.haveEL, EL0, EL1, EL2, EL3, BitVec.reduceBEq, Bool.false_or, Bool.false_eq_true, ↓reduceIte, el3, Bool.true_or]
  have hrun_auth : ∀ (s : State) (keyNum : BitVec 1),
      s.regs = (pacNegEntered see ptr).regs → c1253 s = c1253 pacNegBase →
      ∃ final, (∃ value, Auth ptr 0#64 0#128 false keyNum false s = .ok value final ∧
        c1253 final = if upper then c1253 pacNegBase else c1253 pacNegBase + 1) ∨
        Auth ptr 0#64 0#128 false keyNum false s = .error (.User (.Error_ExceptionTaken ())) final := by
    intro s keyNum hregs hc
    have huserS : Debug.UserCtx s := userCtx_congr huser hregs
    have hshapeS : VheWitnessShape s := sameVheShape hshape hregs
    let init := bumpState 1295 (bumpState 1294 (bumpState 1293 s))
    obtain ⟨tbi, a, htbi, hregA⟩ := effectiveTBI_el0_returns ptr init huserS.noAArch32Above
    obtain ⟨b, hmtx, hregB⟩ := effectiveMTX_instr_el0 ptr a (hregA.symm ▸ huserS.noAArch32Above)
    have hregB' : b.regs = s.regs := hregB.trans hregA
    obtain ⟨c, hbot, hregC, hcC⟩ := bottomPACBit_c1253 (BitVec.setWidth 1 (BitVec.join1 [BitVec.access ptr 55])) b
      (userCtx_congr huserS hregB') (sameVheShape hshapeS hregB')
      (hregB'.symm ▸ hregs.symm ▸ ht1sz) (hregB'.symm ▸ hregs.symm ▸ hns)
    have hcInit : c1253 init = c1253 pacNegBase := by
      rw [← hc]
      exact (draw_c1253_kept 1295 _ (by decide)).trans ((draw_c1253_kept 1294 _ (by decide)).trans (draw_c1253_kept 1293 _ (by decide)))
    have hcB : c1253 b = c1253 pacNegBase :=
      (c1253_mtx ptr a 0#1 b hmtx).trans ((c1253_tbi ptr init tbi a htbi).trans hcInit)
    have hbit : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access ptr 55]) == 0#1) = !upper := by
      cases upper <;> decide
    have hcFinal : c1253 c = if upper then c1253 pacNegBase else c1253 pacNegBase + 1 := by
      rw [hcC, hcB, hbit]; cases upper <;> rfl
    have hfeat := matchesChip_of_full hshapeS.hardware.full
    have hauth := auth_instr_c1253 (E := fun _ => True) ptr 0#64 0#128 keyNum s huserS
      (if upper then c1253 pacNegBase else c1253 pacNegBase + 1)
      (featureAt_of_commonFeature hfeat (f := .FEAT_PACIMP) (by decide))
      (featureAt_of_commonFeature hfeat (f := .FEAT_PACQARMA3) (by decide))
      (featureAt_of_commonFeature hfeat (f := .FEAT_PAuth2) (by decide))
      (featureAt_of_commonFeature hfeat (f := .FEAT_FPACCOMBINE) (by decide))
      tbi a b c htbi hregA hmtx hbot (hregC.trans hregB') hcFinal
      (fun u hu => by
        obtain ⟨out, hout⟩ := reportAfterPAC _ s u hu huserS (by rw [hregs]; change haltedAt (vheWitness (-1)).regs = false; unfold haltedAt; rfl)
          (by unfold CatchQuiet; rw [hregs]; rfl) (thisInstrA64_iff.2 (by rw [hregs]; rfl)) hshapeS.hardware.full
        exact ⟨out, hout, trivial⟩)
    obtain ⟨final, ⟨v, hv, hcf⟩ | ⟨herr, _⟩⟩ := hauth
    · exact ⟨final, Or.inl ⟨v, hv, hcf⟩⟩
    · exact ⟨final, Or.inr herr⟩
  cases keyA
  · simp only [Bool.false_eq_true, ↓reduceIte, action, authIB_factor]
    let st := bumpState 1330 (bumpState 1329 (bumpState 1328 (pacNegEntered see ptr)))
    obtain ⟨s, hr, hregs, hc0⟩ := pacEl0Controls_c1253 _get_SCTLR_EL1_Type_EnIB _get_SCTLR_EL2_Type_EnIB st
      (userCtx_congr huser rfl) (sameVheShape hshape rfl) hns
    have hctrl : pacEl0Controls _get_SCTLR_EL1_Type_EnIB _get_SCTLR_EL2_Type_EnIB st = .ok (1#1, false, false) s := by
      simpa only [show _get_SCTLR_EL2_Type_EnIB (Register.SCTLR_EL2.get st.regs) = 1#1 from base_enIB,
        show (_get_SCR_EL3_Type_API (Register.SCR_EL3.get st.regs) == 0#1) = false from base_api] using hr
    have hcS : c1253 s = c1253 pacNegBase :=
      hc0.trans ((draw_c1253_kept 1330 _ (by decide)).trans
        ((draw_c1253_kept 1329 _ (by decide)).trans (draw_c1253_kept 1328 _ (by decide))))
    have hfront : authFromControls Register.APIBKeyHi_EL1 Register.APIBKeyLo_EL1 1328
        _get_SCTLR_EL1_Type_EnIB _get_SCTLR_EL2_Type_EnIB _get_SCTLR_EL3_Type_EnIB
        ptr 0#64 1#1 1332 1331 (pacNegEntered see ptr) = Auth ptr 0#64 0#128 false 1#1 false s := by
      obtain ⟨_, drawA⟩ := boolDraw_ok 1328 (pacNegEntered see ptr)
      obtain ⟨_, drawB⟩ := boolDraw_ok 1329 (bumpState 1328 (pacNegEntered see ptr))
      obtain ⟨_, drawC⟩ := bitDraw_ok 1330 1 (bumpState 1329 (bumpState 1328 (pacNegEntered see ptr)))
      change (do let l ← ArmFull.occLabel 1328; undefined_bool_at l () : SailM Bool) _ = .ok _ _ at drawA
      change (do let l ← ArmFull.occLabel 1329; undefined_bool_at l () : SailM Bool) _ = .ok _ _ at drawB
      change (do let l ← ArmFull.occLabel 1330; undefined_bitvector_at l 1 : SailM (BitVec 1)) _ = .ok _ _ at drawC
      unfold authFromControls
      rw [Regime.bind_okS drawA, Regime.bind_okS drawB, Regime.bind_okS drawC,
        readBind, readBind, readBind, IsaWitness.Std.pstate_get, show st.regs = (pacNegEntered see ptr).regs from rfl,
        huser.el0, keyControls_el0, Regime.bind_okS hctrl]
      have hk : Sail.BitVec.extractLsb (Register.APIBKeyHi_EL1.get (pacNegEntered see ptr).regs) 63 0 +++
          Sail.BitVec.extractLsb (Register.APIBKeyLo_EL1.get (pacNegEntered see ptr).regs) 63 0 = 0#128 := by change Sail.BitVec.extractLsb 0#64 63 0 +++ Sail.BitVec.extractLsb 0#64 63 0 = 0#128; decide
      rw [hk]; rfl
    rw [hfront]
    exact hrun_auth s 1#1 hregs hcS
  · simp only [↓reduceIte, action, authIA_factor]
    let st := bumpState 1325 (bumpState 1324 (bumpState 1323 (pacNegEntered see ptr)))
    obtain ⟨s, hr, hregs, hc0⟩ := pacEl0Controls_c1253 _get_SCTLR_EL1_Type_EnIA _get_SCTLR_EL2_Type_EnIA st
      (userCtx_congr huser rfl) (sameVheShape hshape rfl) hns
    have hctrl : pacEl0Controls _get_SCTLR_EL1_Type_EnIA _get_SCTLR_EL2_Type_EnIA st = .ok (1#1, false, false) s := by
      simpa only [show _get_SCTLR_EL2_Type_EnIA (Register.SCTLR_EL2.get st.regs) = 1#1 from base_enIA,
        show (_get_SCR_EL3_Type_API (Register.SCR_EL3.get st.regs) == 0#1) = false from base_api] using hr
    have hcS : c1253 s = c1253 pacNegBase :=
      hc0.trans ((draw_c1253_kept 1325 _ (by decide)).trans
        ((draw_c1253_kept 1324 _ (by decide)).trans (draw_c1253_kept 1323 _ (by decide))))
    have hfront : authFromControls Register.APIAKeyHi_EL1 Register.APIAKeyLo_EL1 1323
        _get_SCTLR_EL1_Type_EnIA _get_SCTLR_EL2_Type_EnIA _get_SCTLR_EL3_Type_EnIA
        ptr 0#64 0#1 1327 1326 (pacNegEntered see ptr) = Auth ptr 0#64 0#128 false 0#1 false s := by
      obtain ⟨_, drawA⟩ := boolDraw_ok 1323 (pacNegEntered see ptr)
      obtain ⟨_, drawB⟩ := boolDraw_ok 1324 (bumpState 1323 (pacNegEntered see ptr))
      obtain ⟨_, drawC⟩ := bitDraw_ok 1325 1 (bumpState 1324 (bumpState 1323 (pacNegEntered see ptr)))
      change (do let l ← ArmFull.occLabel 1323; undefined_bool_at l () : SailM Bool) _ = .ok _ _ at drawA
      change (do let l ← ArmFull.occLabel 1324; undefined_bool_at l () : SailM Bool) _ = .ok _ _ at drawB
      change (do let l ← ArmFull.occLabel 1325; undefined_bitvector_at l 1 : SailM (BitVec 1)) _ = .ok _ _ at drawC
      unfold authFromControls
      rw [Regime.bind_okS drawA, Regime.bind_okS drawB, Regime.bind_okS drawC,
        readBind, readBind, readBind, IsaWitness.Std.pstate_get, show st.regs = (pacNegEntered see ptr).regs from rfl,
        huser.el0, keyControls_el0, Regime.bind_okS hctrl]
      have hk : Sail.BitVec.extractLsb (Register.APIAKeyHi_EL1.get (pacNegEntered see ptr).regs) 63 0 +++
          Sail.BitVec.extractLsb (Register.APIAKeyLo_EL1.get (pacNegEntered see ptr).regs) 63 0 = 0#128 := by change Sail.BitVec.extractLsb 0#64 63 0 +++ Sail.BitVec.extractLsb 0#64 63 0 = 0#128; decide
      rw [hk]; rfl
    rw [hfront]
    exact hrun_auth s 0#1 hregs hcS


private theorem lowEq_c1253 {D : Nat → Prop} {s1 s2 : State} (h : LowEq D s1 s2) :
    c1253 s1 = c1253 s2 := by
  have hocc : s1.choiceOcc = s2.choiceOcc := by
    have hr := h.rest
    cases s1; cases s2; cases hr; rfl
  simp [c1253, hocc]

private theorem withPointer_lowEq (p1 p2 : BitVec 64) :
    LowEq (fun _ => False) (pacNegWithPointer p1) (pacNegWithPointer p2) := by
  refine ⟨?_, fun _ _ => rfl, rfl⟩
  change { pacNegBase.regs with gpr := pacNegBase.regs.gpr.set 30 p2 (by decide) } =
    userContentOf { pacNegBase.regs with gpr := pacNegBase.regs.gpr.set 30 p1 (by decide) }
                  { pacNegBase.regs with gpr := pacNegBase.regs.gpr.set 30 p2 (by decide) }
  have he : userContentOf { pacNegBase.regs with gpr := pacNegBase.regs.gpr.set 30 p1 (by decide) }
      { pacNegBase.regs with gpr := pacNegBase.regs.gpr.set 30 p2 (by decide) } =
      { userContentOf pacNegBase.regs pacNegBase.regs with gpr := pacNegBase.regs.gpr.set 30 p2 (by decide) } := rfl
  rw [he, ← (lowEq_refl (fun _ => False) pacNegBase).regs]

/-- Two-run symbolic negative control for `AUTIA`/`AUTIB` on GB10 VHE:
starting from two `LowEq` states differing only in pointer bit 55 (`pacNegSignedInput false`
vs `pacNegSignedInput true`, `gpr[30]`), `AuthIA`/`AuthIB` cannot produce `LowEq` post-states
because site 1253 (TG0 granule decode) is incremented on the lower half and not on the
upper half. This justifies the `PublicPointerOperand` per-form hypothesis. -/
public theorem pac_authKey_two_run_differs (keyA : Bool) (D : Nat → Prop) :
    let see := if keyA then Autia.form.seeIndex else Autib.form.seeIndex
    let action (ptr : BitVec 64) := if keyA then AuthIA ptr 0#64 false else AuthIB ptr 0#64 false
    LowEq (fun _ => False) (pacNegWithPointer (pacNegSignedInput false)) (pacNegWithPointer (pacNegSignedInput true)) ∧
    ∀ v1 v2 t1 t2,
      action (pacNegSignedInput false) (pacNegEntered see (pacNegSignedInput false)) = .ok v1 t1 →
      action (pacNegSignedInput true) (pacNegEntered see (pacNegSignedInput true)) = .ok v2 t2 →
      ¬ LowEq D t1 t2 := by
  intro see action
  refine ⟨withPointer_lowEq _ _, fun v1 v2 t1 t2 h1 h2 hlow => ?_⟩
  obtain ⟨f1, ⟨_, hf1, hc1⟩ | hf1⟩ := authKey_c1253 keyA false
  · obtain ⟨f2, ⟨_, hf2, hc2⟩ | hf2⟩ := authKey_c1253 keyA true
    · change action (pacNegSignedInput false) (pacNegEntered see (pacNegSignedInput false)) = .ok _ f1 at hf1
      change action (pacNegSignedInput true) (pacNegEntered see (pacNegSignedInput true)) = .ok _ f2 at hf2
      rw [h1] at hf1; cases hf1
      rw [h2] at hf2; cases hf2
      simp only [Bool.false_eq_true, ↓reduceIte] at hc1 hc2
      have heq := lowEq_c1253 hlow
      rw [hc1, hc2] at heq
      omega
    · change action (pacNegSignedInput true) (pacNegEntered see (pacNegSignedInput true)) = .error _ f2 at hf2
      rw [h2] at hf2; cases hf2
  · change action (pacNegSignedInput false) (pacNegEntered see (pacNegSignedInput false)) = .error _ f1 at hf1
    rw [h1] at hf1; cases hf1


end IsaWitness.Chip.GB10
