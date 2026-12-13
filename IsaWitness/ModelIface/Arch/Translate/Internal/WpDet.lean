module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.WpProj
public import IsaWitness.ModelIface.Arch.Translate.Internal.Facts
public import IsaWitness.ModelIface.Arch.Translate.Internal.WpEL10Hi
public import IsaWitness.ModelIface.Arch.Translate.Internal.WpEL10Lo
public import IsaWitness.ModelIface.Arch.Translate.Internal.WpEL20Hi
public import IsaWitness.ModelIface.Arch.Translate.Internal.WpEL20Lo

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

set_option maxRecDepth 100000

/-- A query whose two runs agree returns, from any state with `s0`'s registers, the value `cfgAt`
  saw. -/
theorem EvalTo.ofDetH {α : Type} {m : SailM α} {s0 s : State} {v : α} (h : DetH m m s0 (fun a b =>
    a = b))
    (hv : runVal m s = some v) (hs : s.regs = s0.regs) : EvalTo m s0 v := fun t ht => by
  obtain ⟨w, u, h1, g, hw⟩ := DetH.runVal (p := id) h hv hs t ht
  simp only [id] at hw
  subst hw
  exact ⟨u, h1, g⟩

theorem haveS1TG_det (tg : TGx) (s0 : State) :
    DetH (AArch64_HaveS1TG tg) (AArch64_HaveS1TG tg) s0 (fun a b => a = b) := by
  cases tg <;> (unfold AArch64_HaveS1TG; det_tac)

theorem el2Enabled_det (s0 : State) : DetH (EL2Enabled ()) (EL2Enabled ()) s0 (fun a b => a = b) :=
    by
  unfold EL2Enabled; det_tac

theorem access55 (va : BitVec 64) : BitVec.access va 55 = BitVec.ofBool (va.getLsbD 55) := by
  unfold BitVec.access; congr 1

theorem getVARange_lower (va : BitVec 64) :
    (AArch64_GetVARange va == VARange.VARange_LOWER) = !va.getLsbD 55 := by
  unfold AArch64_GetVARange
  rw [access55]
  generalize va.getLsbD 55 = b
  cases b <;> rfl

/-- The walk parameters of any run (from `cfgAt`'s registers) agree with the ones `cfgAt` read on
  `wpProj`. -/
theorem wp_det {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 : S1TTWParams} (hf : CfgFacts s va c
    wp0)
    (hs : s.regs = s0.regs) :
    RegsRuns (AArch64_GetS1TTWParams c.regime SecurityState.SS_NonSecure va) s0 (fun w =>
        wpProj w = wpProj wp0) := by
  obtain ⟨tg, hdec, hhas⟩ := hf.tg
  have hHas : EvalTo (AArch64_HaveS1TG tg) s0 true := EvalTo.ofDetH (haveS1TG_det tg s0) hhas hs
  have hv1 := hf.v1
  have hwp := hf.wpRun
  have hel2 := hf.el2
  unfold tgDecode at hdec
  rw [hs] at hdec
  revert hdec hv1 hwp hel2
  generalize c.regime = r
  intro hdec hv1 hwp hel2
  cases r <;> simp only [isV1Regime, isEL10, Bool.false_eq_true, ite_true, ite_false] at hv1 hdec ⊢
  · -- EL20
    cases hb : va.getLsbD 55 <;> simp only [hb, Bool.false_eq_true, ite_true, ite_false] at hdec
    · exact (WpEL20Lo_det va s0 tg (by rw [getVARange_lower, hb]; rfl) hdec hHas).runVal hwp hs
    · exact (WpEL20Hi_det va s0 tg (by rw [getVARange_lower, hb]; rfl) hdec hHas).runVal hwp hs
  · -- EL10
    obtain ⟨e, he, hne⟩ := hel2
    simp only [isEL10, Bool.true_and, Bool.not_eq_true'] at hne
    subst hne
    have hEL2 : EvalTo (EL2Enabled ()) s0 false := EvalTo.ofDetH (el2Enabled_det s0) he hs
    cases hb : va.getLsbD 55 <;> simp only [hb, Bool.false_eq_true, ite_true, ite_false] at hdec
    · exact (WpEL10Lo_det va s0 tg (by rw [getVARange_lower, hb]; rfl) hdec hEL2 hHas).runVal hwp hs
    · exact (WpEL10Hi_det va s0 tg (by rw [getVARange_lower, hb]; rfl) hdec hEL2 hHas).runVal hwp hs

end IsaWitness.Std.Translate.Proof
