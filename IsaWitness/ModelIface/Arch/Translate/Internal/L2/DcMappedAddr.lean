module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcMappedS1
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.TopAddr
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcMappedPerms
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcAlignment
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcScope
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.TopFull
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.TopFull
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate
set_option autoImplicit false

private theorem mapped_full
    {s : State} {va : BitVec 64} {c : Cfg} {wp0 : S1TTWParams} (F : CfgFacts s va c wp0)
    {acc : AccessDescriptor} (I : DcScope s va acc c)
    {pa : Nat} (M : DcMapped c (memOf s) (accessOf acc true) va pa)
    (t : State) (ht : t.regs = s.regs) (hm : t.mem = s.mem) :
    Runs (AArch64_FullTranslate va acc true) t (fun ad u =>
      ad.fault.statuscode = Fault.Fault_None ∧ ad.paddress.address.toNat = pa ∧ u.regs = s.regs) :=
          by
  have hreg : EvalTo (TranslationRegime acc.el) s c.regime := by
    rw [I.el0]; exact EvalTo.ofDetH (regime0_det s) F.regime rfl
  obtain ⟨e, he, hne⟩ := F.el2
  have hel2 : EvalTo (EL2Enabled ()) s e := EvalTo.ofDetH (el2Enabled_det _) he rfl
  unfold AArch64_FullTranslate
  refine Runs.bind (Runs.frameOk (by frame_tac2) fun _ t1 f1 => ?_)
  refine Runs.bind (Runs.evalTo hreg (f1.1.trans ht) fun t2 f2 => ?_)
  refine Runs.bind (Runs.regsQ (noFault1_fields_q acc s) (f2.1.trans (f1.1.trans ht)) fun f t3 f3
      hf => ?_)
  refine Runs.bind (Runs.frameOk (by frame_tac2) fun _ t4 f4 => ?_)
  have f14 : Frame t t4 := f1.trans (f2.trans (f3.trans f4))
  refine Runs.bind (Runs.mono (mapped_s1 mapped_perms dc_alignment_ok F rfl I M f hf.1 t4
      (f14.1.trans ht) (f14.2.1.trans hm))
    fun r u hp => ?_)
  obtain ⟨ats,ng,gp,hout,hu⟩ := hp
  obtain ⟨fault, ipa⟩ := r
  simp only [S1Out] at hout
  obtain ⟨hn, hag⟩ := hout
  have hfin : ∀ u', Frame u u' → ipa.fault.statuscode = Fault.Fault_None ∧
      ipa.paddress.address.toNat = pa ∧ u'.regs = s.regs :=
    fun u' g => ⟨hag.2.1,hag.2.2.1,g.1.trans hu⟩
  have hn' : (fault.statuscode != Fault.Fault_None) = false := by
    rw [hn]; rfl
  simp only [hn', Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.evalTo hel2 hu fun u1 g1 => ?_)
  refine Runs.bind (Runs.assert (by rw [I.nonsecure]; rfl) ?_)
  rcases regime_v1_cases F.v1 with hr | hr
  · rw [hr]
    refine Runs.bind (Runs.pure ?_)
    exact Runs.pure (hfin u1 g1)
  · rw [hr]
    have he0 : e = false := by rw [hr] at hne; simpa [isEL10] using hne
    refine Runs.bind (Runs.evalTo hel2 (g1.1.trans hu) fun u2 g2 => ?_)
    rw [he0]
    exact Runs.pure (hfin u2 (g1.trans g2))

/-- A readable and writable normal mapping gives a real nonfaulting cache translation. -/
public theorem dcMapped_run {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {pa :
    Nat}
    (I : DcScope s va acc c) (M : DcMapped c (memOf s) (accessOf acc true) va pa) (size : Int) :
    ∃ ad u, AArch64_TranslateAddress va acc true size s = .ok ad u ∧
      IsFault ad = false ∧ ad.paddress.address.toNat = pa := by
  change Runs _ s (fun ad _ => IsFault ad = false ∧ ad.paddress.address.toNat = pa)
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
  refine Runs.bind (Runs.mono (mapped_full F I M t4 e14.1 e14.2.1) fun r u hp => ?_)
  obtain ⟨hn,hpa,hu⟩ := hp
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
  refine Runs.bind (Runs.evalTo (EvalTo.readPure _ _) (g2.1.trans (g1.1.trans hu)) fun u3 g3 => ?_)
  simp only [I.noSPE, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.endT _ fun u4 e4 => Runs.pure ?_)
  exact ⟨by simp only [IsFault, hfd.1]; rfl, hpa⟩

end IsaWitness.Std.Translate.Proof
