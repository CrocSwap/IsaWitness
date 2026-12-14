/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.TakeException
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.WpDet

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive IsaWitness.Std.Regime
open IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 1500000

private theorem maximum_keeps (tgx : TGx) (s : State) :
    ∃ maximum, AArch64_MaxTxSZ tgx s = .ok maximum s ∧ 39 ≤ maximum := by
  let maximum := if featureAt s.regs .FEAT_TTST then
    match tgx with | .TGx_4KB => 48 | .TGx_16KB => 48 | .TGx_64KB => 47
    else (39 : Int)
  refine ⟨maximum, ?_, ?_⟩
  · simp only [AArch64_MaxTxSZ, HaveSmallTranslationTableExt, feature_run, Bind.bind, EStateM.bind,
      pure, EStateM.pure, maximum]
    rfl
  · unfold maximum
    split <;> cases tgx <;> decide

private theorem minimum_keeps (regime : Regime) (tgx : TGx) (ds : BitVec 1) (s : State) :
    ∃ minimum, AArch64_S1MinTxSZ regime 0#1 ds tgx s = .ok minimum s ∧ minimum ≤ 16 := by
  let available := featureAt s.regs .FEAT_LVA
  let reduced := (available && (tgx == .TGx_64KB)) || (ds == 1#1)
  let minimum : Int := if reduced then 12 else 16
  refine ⟨minimum, ?_, ?_⟩
  · simp only [AArch64_S1MinTxSZ, Have56BitVAExt, Have52BitVAExt, feature_run,
      Bind.bind, EStateM.bind, pure, EStateM.pure, Bool.false_eq_true, ↓reduceIte,
      BitVec.reduceBEq, Bool.and_false, available, reduced, minimum]
  · dsimp only [minimum]
    split <;> decide

/-- A permitted address size passes the model's effective TxSZ checks for
the 64-bit descriptor format. The common interval follows from the model's
maximum and minimum queries. -/
theorem pacEffectiveTxSZ_of_ordinarySize (regime : Regime) (wp : S1TTWParams) (s : State)
    (descriptor : wp.d128 = 0#1) (sizeMin : 16 ≤ wp.txsz.toNat) (sizeMax : wp.txsz.toNat ≤ 39) :
    AArch64_PACEffectiveTxSZ regime wp s = .ok wp.txsz s := by
  obtain ⟨maximum, maxRan, maxWide⟩ := maximum_keeps wp.tgx s
  obtain ⟨minimum, minRan, minWide⟩ := minimum_keeps regime wp.tgx wp.ds s
  have low : ((BitVec.toNat wp.txsz) <b minimum) = false := by
    change decide ((wp.txsz.toNat : Int) < minimum) = false
    exact decide_eq_false (by omega)
  have high : ((BitVec.toNat wp.txsz) >b maximum) = false := by
    change decide (maximum < (wp.txsz.toNat : Int)) = false
    exact decide_eq_false (by omega)
  have minAt : AArch64_S1MinTxSZ regime wp.d128 wp.ds wp.tgx s = .ok minimum s := by
    rwa [descriptor]
  have noFault : AArch64_S1TxSZFaults regime wp s = .ok false s := by
    simp only [AArch64_S1TxSZFaults, Regime.bind_okS minAt, Regime.bind_okS maxRan, low, high,
      Bool.false_eq_true, ↓reduceIte]
    rfl
  simp only [AArch64_PACEffectiveTxSZ, SailME.run, PreSail.PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.lift, ExceptT.bind, ExceptT.bindCont, ExceptT.pure, bind, EStateM.bind, EStateM.map,
    liftM, monadLift, MonadLift.monadLift, Functor.map,
    minAt, maxRan, noFault, low, high, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure]

/-- The bottom PAC bit is derived from the effective size returned by the
actual stage-one query in the ordinary 64-bit descriptor range. -/
theorem bottomPACBit_of_walkSize (top : BitVec 1) (s : State)
    (regime : Regime) (security : SecurityState) (size : BitVec 6)
    (sizeMin : 16 ≤ size.toNat) (sizeMax : size.toNat ≤ 39)
    (regimeRun : ∀ t, t.regs = s.regs → ∃ u, TranslationRegime s.regs.PSTATE.EL t = .ok regime u ∧
      u.regs = s.regs)
    (secureRun : ∀ t, t.regs = s.regs → ∃ u, CurrentSecurityState () t = .ok security u ∧ u.regs =
      s.regs)
    (walkRun : ∀ t, t.regs = s.regs → ∃ wp u,
      AArch64_GetS1TTWParams regime security (BitVec.replicateBits top 64) t = .ok wp u ∧
        u.regs = s.regs ∧ wp.txsz = size ∧ wp.d128 = 0#1) :
    ∃ t, CalculateBottomPACBit top s = .ok (64 - (size.toNat : Int)) t ∧ t.regs = s.regs := by
  obtain ⟨u, regimeQuery, sameU⟩ := regimeRun s rfl
  obtain ⟨v, securityQuery, sameV⟩ := secureRun u sameU
  obtain ⟨wp, t, walkQuery, sameT, sizeEq, descriptor⟩ := walkRun v sameV
  have level : readReg Register.PSTATE s = .ok s.regs.PSTATE s := rfl
  have exactSize := pacEffectiveTxSZ_of_ordinarySize regime wp t descriptor
    (sizeEq.symm ▸ sizeMin) (sizeEq.symm ▸ sizeMax)
  rw [sizeEq] at exactSize
  refine ⟨t, ?_, sameT⟩
  simp only [CalculateBottomPACBit, Regime.bind_okS level, Regime.bind_okS regimeQuery,
    Regime.bind_okS securityQuery, Regime.bind_okS walkQuery, Regime.bind_okS exactSize]
  rfl

end IsaWitness.Std.UserView.Decode
end
