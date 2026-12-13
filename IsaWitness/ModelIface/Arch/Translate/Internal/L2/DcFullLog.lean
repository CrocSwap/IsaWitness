module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcS1Log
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

/-- Lift the cache walk to full translation, retaining its actual descriptor update
and the fault fields returned by the model. Cache operations never fetch instructions. -/
public theorem fullTranslate_cache_log (step : StDcS1Log)
    {s : State} {va : BitVec 64} {c : Cfg} {wp0 : S1TTWParams} (F : CfgFacts s va c wp0)
    {acc : AccessDescriptor} (I : DcScope s va acc c)
    (t : State) (ht : t.regs = s.regs) (hm : t.mem = s.mem) :
    Runs (AArch64_FullTranslate va acc true) t (fun ad u =>
      ∃ o up evs, FullOut s va acc c o ad ∧ FrameUpd c.ee t u evs up ∧
        DcEvidence c (memOf s) acc va o up ∧
        DcLog (translate c (memOf s) (accessOf acc true) va) evs up) := by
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
  refine Runs.bind (Runs.mono (step F rfl I f hf.1 t4 (f14.1.trans ht) (f14.2.1.trans hm))
    fun r u hp => ?_)
  obtain ⟨o, up, evs, hout, hupd, hacc⟩ := hp
  obtain ⟨fault, ipa⟩ := r
  have hupd' : FrameUpd c.ee t u ([] ++ evs) up :=
    FrameEv.then_upd (Frame.ev f14) hupd
  rw [List.nil_append] at hupd'
  have hu : u.regs = s.regs := hupd'.1.trans ht
  cases o with
  | ok pa a nG gp =>
    simp only [S1Out] at hout
    obtain ⟨hn, hag⟩ := hout
    have hfin : ∀ u', Frame u u' → (∃ o up evs, FullOut s va acc c o ipa ∧
        FrameUpd c.ee t u' evs up ∧ DcEvidence c (memOf s) acc va o up ∧
        DcLog (translate c (memOf s) (accessOf acc true) va) evs up) :=
      fun u' g =>
      ⟨.ok pa a nG gp, up, evs, ⟨hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2⟩, hupd'.then_frame g,
          hacc⟩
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
  | fault k l =>
    simp only [S1Out] at hout
    obtain ⟨hk, hl, ha, stage, gpc⟩ := hout
    have hne' : (fault.statuscode != Fault.Fault_None) = true := by rw [hk]; cases k <;> rfl
    simp only [hne', ↓reduceIte]
    exact Runs.regsQ (createFaulty_q va fault _) hu fun ad u2 f5 had =>
      ⟨.fault k l, up, evs, by
        exact ⟨had ▸ hk, had ▸ hl, had ▸ (ha.trans hf.2.1),
          had ▸ stage, had ▸ (gpc.trans hf.2.2.2)⟩, hupd'.then_frame f5, hacc⟩

end IsaWitness.Std.Translate.Proof

