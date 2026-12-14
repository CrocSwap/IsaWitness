module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcTopFull
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.TopAddr
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hIgp : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
set_option linter.unusedSectionVars false
noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate
set_option autoImplicit false

/-- The cache constructors all use aligned, non-fetch translation. Keep the
actual address and fault record, including the stage and GPC fields. -/
public theorem translateAddress_cache (step : StDcS1) {s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} (I : DcScope s va acc c) (size : Int) :
    Runs (AArch64_TranslateAddress va acc true size) s (fun ad u =>
      ∃ o up evs, Agrees s va acc c o ad ∧ FrameUpd c.ee s u evs up ∧
        DcEvidence c (memOf s) acc va o up ∧
        (∀ k l, o = .fault k l → ad.fault.secondstage = false ∧ ad.fault.gpcf.gpf = .GPCF_None)) :=
            by
  obtain ⟨wp0, F⟩ := cfgAt_facts I.cfg
  have hcss : RegsFrameOk (CurrentSecurityState ()) s :=
    RegsFrameOk.ofEvalTo (EvalTo.ofDetH (css_det s) I.curSS rfl)
  have hreg : EvalTo (TranslationRegime acc.el) s c.regime := by
    rw [I.el0]; exact EvalTo.ofDetH (regime0_det s) F.regime rfl
  have hnv : (acc.acctype == AccessType.AccessType_NV2) = false := by
    rcases I.kind.2 with h | h | h <;> rw [h.1] <;> rfl
  have hb : (acc.acctype == AccessType.AccessType_IFETCH) = false := by
    rcases I.kind.2 with h | h | h <;> rw [h.1] <;> rfl
  have hrme : EvalTo (HaveRME ()) s false := EvalTo.ofDetH (rme_det _) F.rme rfl
  obtain ⟨⟨g, hg, hgq⟩, hh⟩ := I.debugQuiet
  have hgE := EvalTo.ofDetH (gde_det _) hg rfl
  have hhE := EvalTo.ofDetH (halt_det _) hh rfl
  unfold AArch64_TranslateAddress
  refine Runs.bind (Runs.evalTo (EvalTo.readPure _ _) rfl fun t1 f1 => ?_)
  simp only [I.noSPE, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.evalTo hreg f1.1 fun t2 f2 => ?_)
  refine Runs.bind (Runs.regsFrameOk (startInfo_ok s hcss c.regime F.v1 _ _ _ _) (f2.1.trans f1.1)
    fun tsi t3 f3 => ?_)
  refine Runs.bind (Runs.startT tsi fun t4 e4 => ?_)
  have e14 : FrameEv s t4 [Event.translationStart tsi] := by
    simpa only [List.nil_append] using (Frame.ev (f1.trans (f2.trans f3))).trans e4
  refine Runs.bind (Runs.mono (fullTranslate_cache step F I t4 e14.1 e14.2.1) fun r u hp => ?_)
  obtain ⟨o, up, evs, hout, hupd, hacc⟩ := hp
  have hupd' : FrameUpd c.ee s u ([Event.translationStart tsi] ++ evs) up :=
    FrameEv.then_upd e14 hupd
  have hu : u.regs = s.regs := hupd'.1
  cases o with
  | ok pa a nG gp =>
    simp only [FullOut] at hout
    obtain ⟨hn, hpa, hsp, hat⟩ := hout
    have hnf : IsFault r = false := by simp only [IsFault, hn]; rfl
    have hc1 : (!IsFault r && acc.acctype != AccessType.AccessType_IFETCH) = true := by
      simp only [hnf, bne, hb]; rfl
    simp only [hc1, ↓reduceIte]
    refine Runs.bind (Runs.bind (Runs.regsQ (checkDebug_q va acc size hnv hgE hgq hhE) hu
      fun fd u1 g1 hfd => Runs.pure ?_))
    refine Runs.bind (Runs.bind (Runs.evalTo hrme (g1.1.trans hu) fun u2 g2 => ?_))
    simp only [Bool.false_and, pure_bind, Bool.false_eq_true, ↓reduceIte]
    refine Runs.pure ?_
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, hb, Bool.and_false]
    refine Runs.bind (Runs.evalTo (EvalTo.readPure _ _) (g2.1.trans (g1.1.trans hu)) fun u3 g3 =>
        ?_)
    simp only [I.noSPE, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine Runs.bind (Runs.endT _ fun u4 e4 => Runs.pure ?_)
    refine ⟨.ok pa a nG gp, up, _, ?_, (hupd'.then_frame (g1.trans (g2.trans g3))).then_ev e4,
      hacc, ?_⟩
    · exact ⟨zeroExtend_self va, hfd.1, hpa, hsp, hat⟩
    · intro _ _ impossible
      cases impossible
  | fault k l =>
    simp only [FullOut] at hout
    obtain ⟨hk', hl, ha, stage, gpc⟩ := hout
    have hf : IsFault r = true := by simp only [IsFault, hk']; cases k <;> rfl
    have hc1 : (!IsFault r && acc.acctype != AccessType.AccessType_IFETCH) = false := by
      simp only [hf]; rfl
    simp only [hc1, Bool.false_eq_true, ↓reduceIte, pure_bind]
    refine Runs.bind (Runs.bind (Runs.evalTo hrme hu fun u2 g2 => ?_))
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine Runs.pure ?_
    have hc2 : (!IsFault r && acc.acctype == AccessType.AccessType_IFETCH) = false := by
      simp only [hf]; rfl
    simp only [hc2, Bool.false_eq_true, ↓reduceIte, pure_bind]
    refine Runs.bind (Runs.evalTo (EvalTo.readPure _ _) (g2.1.trans hu) fun u3 g3 => ?_)
    simp only [I.noSPE, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine Runs.bind (Runs.endT _ fun u4 e4 => Runs.pure ?_)
    refine ⟨.fault k l, up, _, ?_, (hupd'.then_frame (g2.trans g3)).then_ev e4,
      hacc, fun _ _ _ => ⟨stage, gpc⟩⟩
    exact ⟨zeroExtend_self va, hk', hl, ha⟩

end IsaWitness.Std.Translate.Proof
