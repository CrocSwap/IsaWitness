/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.UserS1Top
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.TopFull

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hIgp : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.Translate.Proof.User
open IsaWitness.Std.Translate
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

theorem fullTranslate_class {s : State} {va : BitVec 64} {c : Cfg} {wp0 : S1TTWParams} (F : CfgFacts
    s va c wp0)
    {acc : AccessDescriptor} (I : InScope s va acc c)
    (hk : acc.acctype = AccessType.AccessType_GPR ∨ acc.acctype = AccessType.AccessType_IFETCH ∨
      acc.acctype = AccessType.AccessType_ASIMD)
    (aligned : Bool) (t : State) (ht : t.regs = s.regs) (hm : t.mem = s.mem) :
    Runs (AArch64_FullTranslate va acc aligned) t (fun ad u =>
      let R := translate c (memOf s) (accessOf acc aligned) va
      ∃ alt ∈ R.alts, ∃ evs, FullOut s va acc c alt.outcome ad ∧ classAt alt.outcome ad ∧ FrameUpd
          c.ee (leafBase acc R t) u evs alt.update ∧
        memAccesses evs = accessesOf R alt.update) := by
  have hreg : EvalTo (TranslationRegime acc.el) s c.regime := by
    rw [I.el0]; exact EvalTo.ofDetH (regime0_det s) F.regime rfl
  generalize hR : translate c (memOf s) (accessOf acc aligned) va = R
  obtain ⟨e, he, hne⟩ := (F.leafBase acc R).el2
  have hel2 : EvalTo (EL2Enabled ()) (leafBase acc R s) e := EvalTo.ofDetH (el2Enabled_det _) he rfl
  unfold AArch64_FullTranslate
  refine Runs.bind (Runs.frameOk (by frame_tac2) fun _ t1 f1 => ?_)
  refine Runs.bind (Runs.evalTo hreg (f1.1.trans ht) fun t2 f2 => ?_)
  refine Runs.bind (Runs.regsQ (noFault1_fields_q acc s) (f2.1.trans (f1.1.trans
      ht)) fun f t3 f3 hf => ?_)
  refine Runs.bind (Runs.frameOk (by frame_tac2) fun _ t4 f4 => ?_)
  have f14 : Frame t t4 := f1.trans (f2.trans (f3.trans f4))
  refine Runs.bind (Runs.mono (s1translate_class F rfl I hk aligned f hf.1 t4 (f14.1.trans
      ht) (f14.2.1.trans hm))
    fun r u hp => ?_)
  obtain ⟨alt, halt, evs, hout, hclass, hupd, hacc⟩ := hp
  simp only [hR] at halt hupd hacc
  obtain ⟨fault, ipa⟩ := r
  have hupd' : FrameUpd c.ee (leafBase acc R t) u ([] ++ evs) alt.update :=
    FrameEv.then_upd ((Frame.ev f14).leafBase acc R) hupd
  rw [List.nil_append] at hupd'
  have hu : u.regs = (leafBase acc R s).regs := hupd'.1.trans (leafBase_regs ht)
  unfold S1Out at hout
  split at hout
  · rename_i pa a nG gp ho
    obtain ⟨hn, hag⟩ := hout
    have hfin : ∀ u', Frame u u' → (∃ alt ∈ R.alts, ∃ evs, FullOut s va acc c alt.outcome ipa ∧
        classAt alt.outcome ipa ∧
        FrameUpd c.ee (leafBase acc R
            t) u' evs alt.update ∧ memAccesses evs = accessesOf R alt.update) :=
      fun u' g =>
      ⟨alt, halt, evs, by
        rw [ho]; exact ⟨hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2⟩,
        hclass, hupd'.then_frame g, hacc⟩
    have hn' : (fault.statuscode != Fault.Fault_None) = false := by
      simp only at hn; rw [hn]; rfl
    simp only [hn', Bool.false_eq_true, ↓reduceIte]
    refine Runs.bind (Runs.evalTo hel2 hu fun u1 g1 => ?_)
    refine Runs.bind (Runs.assert (by rw [I.nonsecure]; rfl) ?_)
    rcases regime_v1_cases F.v1 with hr | hr
    · rw [hr]
      refine Runs.bind (Runs.pure ?_)
      exact Runs.pure (hfin u1 g1)
    · rw [hr]
      have he0 : e = false := by
        rw [hr] at hne; simpa [isEL10] using hne
      refine Runs.bind (Runs.evalTo hel2 (g1.1.trans hu) fun u2 g2 => ?_)
      rw [he0]
      exact Runs.pure (hfin u2 (g1.trans g2))
  · rename_i k l ho
    obtain ⟨hk, hl, ha, stage, gpc⟩ := hout
    simp only at hk hl ha stage gpc
    have hne' : (fault.statuscode != Fault.Fault_None) = true := by
      rw [hk]; cases k <;> rfl
    simp only [hne', ↓reduceIte]
    exact Runs.regsQ (createFaulty_q va fault _) hu fun ad u2 f5 had =>
      ⟨alt, halt, evs, by
        rw [ho]
        exact ⟨had ▸ hk, had ▸ hl, had ▸ (ha.trans hf.2.1),
          had ▸ stage, had ▸ (gpc.trans hf.2.2.2)⟩, by rw [ho]; trivial, hupd'.then_frame f5, hacc⟩

end IsaWitness.Std.Translate.Proof.User
