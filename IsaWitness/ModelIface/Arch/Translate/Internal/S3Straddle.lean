/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Translate.Internal.S3StraddleEl10
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Translate.Internal.S3StraddleEl20
public import IsaWitness.ModelIface.Arch.Translate.Internal.Facts

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.ArchFacts

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

namespace IsaWitness.Std.ArchFacts.S3Straddle
set_option autoImplicit false
set_option linter.unusedSectionVars false

private theorem minTxSZ_ge (regime : Regime) (ds : BitVec 1) (tgx : TGx)
    (t u : State) (m : Int) (hr : AArch64_S1MinTxSZ regime 0#1 ds tgx t = .ok m u) :
    12 ≤ m := by
  unfold AArch64_S1MinTxSZ at hr
  simp only [show (0#1 == 1#1) = false by decide, Bool.and_false,
    pure, EStateM.pure, Bind.bind, EStateM.bind] at hr
  cases h56 : Have56BitVAExt () t with
  | error _ _ => simp [h56] at hr
  | ok _ s1 =>
    simp only [h56, Bool.false_eq_true, ↓reduceIte] at hr
    repeat' (split at hr)
    all_goals (try cases hr; omega)

theorem txsz_ge_12_pf {s : State} {va : BitVec 64} {c : Translate.Cfg}
    (h : cfgAt s va = some c) : 12 ≤ c.txsz := by
  obtain ⟨wp, F⟩ := cfgAt_facts h
  have hd : wp.d128 = 0#1 := by
    have z := F.zero
    simp only [Bool.and_eq_true, beq_iff_eq] at z
    exact z.1.1.1.1.1.1
  obtain ⟨mn, mx, hmn, _, hle, _⟩ := F.txsz
  rw [hd] at hmn
  have h12 : 12 ≤ mn := by
    unfold runVal at hmn
    cases hr : AArch64_S1MinTxSZ c.regime 0#1 wp.ds wp.tgx s with
    | error _ _ => simp [hr] at hmn
    | ok v u => simp [hr] at hmn; subst hmn; exact minTxSZ_ge _ _ _ _ _ _ hr
  rw [F.txszEq]
  omega

private theorem getVARange_upper (va : BitVec 64) (h : va.getLsbD 55 = true) :
    AArch64_GetVARange va = .VARange_UPPER := by
  have ha : Sail.BitVec.access va 55 = 1#1 := by
    unfold Sail.BitVec.access
    have : va[55]! = true := by simpa using h
    rw [this]; rfl
  unfold AArch64_GetVARange
  rw [ha]; rfl

private def tcrE0pd1 (regime : Regime) (s0 : State) : BitVec 1 :=
  match regime with
  | .Regime_EL20 => _get_TCR_EL2_Type_E0PD1 (Register.TCR_EL2.get s0.regs)
  | _ => _get_TCR_EL1_Type_E0PD1 (Register.TCR_EL1.get s0.regs)

private theorem getS1_e0pd_upper (s0 : State) (b : Bool) (hE : EvalTo (HaveE0PDExt ()) s0 b)
    (regime : Regime) (hreg : regime = .Regime_EL20 ∨ regime = .Regime_EL10)
    (va : BitVec 64) (h55 : va.getLsbD 55 = true) :
    OkR (AArch64_GetS1TTWParams regime .SS_NonSecure va) s0
      (fun a => a.e0pd = if b then tcrE0pd1 regime s0 else 0#1) := by
  have hv := getVARange_upper va h55
  unfold AArch64_GetS1TTWParams
  refine OkR.bind (Q := fun _ => True) (by e0pd_tac; exact undefS1TTW_ok _ _) (fun _ _ => ?_)
  rcases hreg with rfl | rfl
  · show OkR (AArch64_S1TTWParamsEL20 .SS_NonSecure (AArch64_GetVARange va)) s0 _
    rw [hv]; exact el20_e0pd_upper s0 b hE
  · show OkR (AArch64_S1TTWParamsEL10 (AArch64_GetVARange va)) s0 _
    rw [hv]; exact el10_e0pd_upper s0 b hE

theorem e0pd_upper_tcr_pf {s : State} {va : BitVec 64} {c : Translate.Cfg}
    (hcfg : cfgAt s va = some c) (h55 : va.getLsbD 55 = true)
    (hf : featureAt s.regs .FEAT_E0PD = true)
    (h20 : c.regime = .Regime_EL20 → _get_TCR_EL2_Type_E0PD1 (Register.TCR_EL2.get s.regs) = 1#1)
    (h10 : c.regime = .Regime_EL10 → _get_TCR_EL1_Type_E0PD1 (Register.TCR_EL1.get s.regs) = 1#1) :
    c.e0pd = true := by
  obtain ⟨wp, F⟩ := cfgAt_facts hcfg
  have hrr : c.regime = .Regime_EL20 ∨ c.regime = .Regime_EL10 := by
    have hv := F.v1; cases hg : c.regime <;> simp_all [isV1Regime]
  have hOk := getS1_e0pd_upper s _ (e0pd_eval s) c.regime hrr va h55
  have hw : wp.e0pd = if (Register.FeatureImpl.get s.regs)[Sail.Int.toNatChecked
      (num_of_Feature Feature.FEAT_E0PD)]! then tcrE0pd1 c.regime s else 0#1 := by
    have hrun := F.wpRun
    unfold runVal at hrun
    cases hr : AArch64_GetS1TTWParams c.regime .SS_NonSecure va s with
    | error _ _ => simp [hr] at hrun
    | ok v u => simp [hr] at hrun; subst hrun; exact (hOk s v u rfl hr).2
  have hf' : (Register.FeatureImpl.get s.regs)[Sail.Int.toNatChecked
      (num_of_Feature Feature.FEAT_E0PD)]! = true := hf
  rw [F.e0pd, hw, hf']
  simp only [↓reduceIte]
  rcases hrr with h2 | h1
  · simp only [tcrE0pd1, h2, h20 h2, beq_self_eq_true]
  · simp only [tcrE0pd1, h1, h10 h1, beq_self_eq_true]


private theorem alignBits16_toNat_s3 (x : BitVec 64) :
    (Align_bits x (16 : Int)).toNat = x.toNat / 16 * 16 := by
  unfold Align_bits Align_int Slice_int get_slice_int fdiv_int
  simp [Sail.BitVec.toNatInt]
  have hlt := x.isLt
  rw [ite_eq_right (fun h => by
      have : ¬ ((x.toNat : Int) < 0) := by omega
      simp_all)]
  simp only [BitVec.length]
  omega

theorem inQuantity16_toNat_pf {va : BitVec 64} {n : Nat}
    (h : IsaWitness.Std.Mem.Store.inQuantity16 va n) (hn : 1 ≤ n) (hn16 : n ≤ 16) :
    va.toNat % 16 + n ≤ 16 := by
  unfold IsaWitness.Std.Mem.Store.inQuantity16 at h
  have h' := congrArg BitVec.toNat (beq_iff_eq.mp h)
  rw [alignBits16_toNat_s3, alignBits16_toNat_s3] at h'
  have hA : (Sail.BitVec.subInt (Sail.BitVec.addInt va (n : Int)) 1).toNat =
      (va.toNat + n + (2 ^ 64 - 1)) % 2 ^ 64 := by
    unfold Sail.BitVec.subInt Sail.BitVec.addInt
    simp [BitVec.toNat_add, BitVec.toNat_sub]; omega
  rw [hA] at h'
  have := va.isLt; omega

end IsaWitness.Std.ArchFacts.S3Straddle
