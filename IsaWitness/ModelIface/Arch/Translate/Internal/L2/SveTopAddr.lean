/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.SveTopFull
public import IsaWitness.ModelIface.Arch.KitTranslate.Internal.SveEquiv
public import IsaWitness.ModelIface.Arch.KitTranslate.Internal.SveScopeLift
public import IsaWitness.ModelIface.Arch.KitTranslate.Internal.SveScope
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.TopAddr
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.TopAddr

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

/-- Address-translation summary for data and instruction fetch. The same
alternative supplies the fault fields, MAIR class and ordered walk events. -/
theorem translateAddress_with_classV2 {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c :
    Cfg}
    (I : InScopeV2 s va acc c)
    (hk : TranslateKind acc.acctype)
    (aligned : Bool) (size : Int) :
    Runs (AArch64_TranslateAddress va acc aligned size) s (fun ad u =>
      let R := translate c (memOf s) (accessOf acc aligned) va
      ∃ alt ∈ R.alts, ∃ evs, Agrees s va acc c alt.outcome ad ∧ classAt alt.outcome ad ∧
        FrameUpd c.ee (leafBase acc R s) u evs alt.update ∧
        memAccesses evs = accessesOf R alt.update ∧
        (∀ k l, alt.outcome = .fault k l → ad.fault.secondstage = false ∧ ad.fault.gpcf.gpf =
            .GPCF_None)) := by
  obtain ⟨wp0, F⟩ := cfgAt_facts I.cfg
  have hcss : RegsFrameOk (CurrentSecurityState ()) s :=
    RegsFrameOk.ofEvalTo (EvalTo.ofDetH (css_det s) I.curSS rfl)
  have hreg : EvalTo (TranslationRegime acc.el) s c.regime := by
    rw [I.el0]; exact EvalTo.ofDetH (regime0_det s) F.regime rfl
  have hnv : (acc.acctype == AccessType.AccessType_NV2) = false := by
      rcases hk with h | h | h | h <;> rw [h] <;> rfl
  generalize hR : translate c (memOf s) (accessOf acc aligned) va = R
  have I' := I.leafBase R
  have F' := F.leafBase acc R
  have hrme : EvalTo (HaveRME ()) (leafBase acc R s) false := EvalTo.ofDetH (rme_det _) F'.rme rfl
  obtain ⟨⟨g, hg, hgq⟩, hh⟩ := I'.debugQuiet
  have hgE := EvalTo.ofDetH (gde_det _) hg rfl
  have hhE := EvalTo.ofDetH (halt_det _) hh rfl
  rw [AArch64_TranslateAddress.eq_def]
  refine Runs.bind (Runs.evalTo (EvalTo.readPure _ _) rfl fun t1 f1 => ?_)
  simp only [I.noSPE, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.evalTo hreg f1.1 fun t2 f2 => ?_)
  refine Runs.bind (Runs.regsFrameOk (startInfo_ok s hcss c.regime F.v1 _ _ _ _) (f2.1.trans f1.1)
    fun tsi t3 f3 => ?_)
  refine Runs.bind (Runs.startT tsi fun t4 e4 => ?_)
  have e14 : FrameEv s t4 [Event.translationStart tsi] := by
    simpa only [List.nil_append] using (Frame.ev (f1.trans (f2.trans f3))).trans e4
  refine Runs.bind (Runs.mono (fullTranslate_class F I hk aligned t4 e14.1 e14.2.1) fun r u hp =>
      ?_)
  obtain ⟨alt, halt, evs, hout, hclass, hupd, hacc⟩ := hp
  simp only [hR] at halt hupd hacc
  have hupd' : FrameUpd c.ee (leafBase acc R s) u ([Event.translationStart tsi] ++ evs) alt.update
      :=
    FrameEv.then_upd (e14.leafBase acc R) hupd
  have hu : u.regs = (leafBase acc R s).regs := hupd'.1
  unfold FullOut at hout
  split at hout
  · rename_i pa a nG gp ho
    obtain ⟨hn, hpa, hsp, hat⟩ := hout
    have hnf : IsFault r = false := by simp only [IsFault, hn]; rfl
    cases hb : (acc.acctype == AccessType.AccessType_IFETCH)
    · -- data access: the debug check of the data branch
      have hc1 : (!IsFault r && acc.acctype != AccessType.AccessType_IFETCH) = true := by
        simp only [hnf, bne, hb]; rfl
      simp only [hc1, ↓reduceIte]
      refine Runs.bind (Runs.bind (Runs.regsQ (checkDebug_q va acc size hnv hgE hgq hhE) hu
        fun fd u1 g1 hfd => Runs.pure ?_))
      refine Runs.bind (Runs.bind (Runs.evalTo hrme (g1.1.trans hu) fun u2 g2 => ?_))
      simp only [Bool.false_and, pure_bind, Bool.false_eq_true, ↓reduceIte, Bool.and_false]
      refine Runs.pure ?_
      simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, hb, Bool.and_false]
      refine Runs.bind (Runs.evalTo (EvalTo.readPure _ _) (g2.1.trans (g1.1.trans hu)) fun u3 g3 =>
          ?_)
      simp only [I'.noSPE, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      refine Runs.bind (Runs.endT _ fun u4 e4 => Runs.pure ?_)
      refine ⟨alt, halt, _, ?_, hclass, (hupd'.then_frame (g1.trans (g2.trans g3))).then_ev e4,
        by rw [memAccesses_markers, hacc], ?_⟩
      · rw [ho]
        exact ⟨zeroExtend_self va, hfd.1, hpa, hsp, hat⟩
      · intro _ _ impossible
        rw [ho] at impossible
        cases impossible
    · -- instruction fetch: the debug check of the fetch branch
      have hc1 : (!IsFault r && acc.acctype != AccessType.AccessType_IFETCH) = false := by
        simp only [hnf, bne, hb]; rfl
      simp only [hc1, Bool.false_eq_true, ↓reduceIte, pure_bind]
      refine Runs.bind (Runs.bind (Runs.evalTo hrme hu fun u2 g2 => ?_))
      simp only [Bool.false_and, pure_bind, Bool.false_eq_true, ↓reduceIte, Bool.and_false]
      refine Runs.pure ?_
      simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, hnf, Bool.not_false, Bool.and_self]
      refine Runs.bind (Runs.bind (Runs.regsQ (checkDebug_q va acc size hnv hgE hgq hhE) (g2.1.trans
          hu)
        fun fd u1 g1 hfd => Runs.pure ?_))
      refine Runs.bind (Runs.evalTo (EvalTo.readPure _ _) (g1.1.trans (g2.1.trans hu)) fun u3 g3 =>
          ?_)
      simp only [I'.noSPE, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      refine Runs.bind (Runs.endT _ fun u4 e4 => Runs.pure ?_)
      refine ⟨alt, halt, _, ?_, hclass, (hupd'.then_frame (g2.trans (g1.trans g3))).then_ev e4,
        by rw [memAccesses_markers, hacc], ?_⟩
      · rw [ho]
        exact ⟨zeroExtend_self va, hfd.1, hpa, hsp, hat⟩
      · intro _ _ impossible
        rw [ho] at impossible
        cases impossible
  · rename_i k l ho
    obtain ⟨hk', hl, ha, stage, gpc⟩ := hout
    have hf : IsFault r = true := by simp only [IsFault, hk']; cases k <;> rfl
    have hc1 : (!IsFault r && acc.acctype != AccessType.AccessType_IFETCH) = false := by
      simp only [hf]; rfl
    simp only [hc1, Bool.false_eq_true, ↓reduceIte, pure_bind]
    refine Runs.bind (Runs.bind (Runs.evalTo hrme hu fun u2 g2 => ?_))
    simp only [Bool.false_and, pure_bind, Bool.false_eq_true, ↓reduceIte, Bool.and_false]
    refine Runs.pure ?_
    have hc2 : (!IsFault r && acc.acctype == AccessType.AccessType_IFETCH) = false := by
      simp only [hf]; rfl
    simp only [hc2, Bool.false_eq_true, ↓reduceIte, pure_bind]
    refine Runs.bind (Runs.evalTo (EvalTo.readPure _ _) (g2.1.trans hu) fun u3 g3 => ?_)
    simp only [I'.noSPE, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine Runs.bind (Runs.endT _ fun u4 e4 => Runs.pure ?_)
    refine ⟨alt, halt, _, ?_, hclass, (hupd'.then_frame (g2.trans g3)).then_ev e4,
      by rw [memAccesses_markers, hacc], fun _ _ _ => ⟨stage, gpc⟩⟩
    rw [ho]
    exact ⟨zeroExtend_self va, hk', hl, ha⟩

theorem translateAddress_with_fault_fieldsV2 {s : State} {va : BitVec 64} {acc : AccessDescriptor}
    {c : Cfg}
    (I : InScopeV2 s va acc c)
    (hk : TranslateKind acc.acctype)
    (aligned : Bool) (size : Int) :
    Runs (AArch64_TranslateAddress va acc aligned size) s (fun ad u =>
      let R := translate c (memOf s) (accessOf acc aligned) va
      ∃ alt ∈ R.alts, ∃ evs, Agrees s va acc c alt.outcome ad ∧ FrameUpd c.ee (leafBase acc R s) u
          evs alt.update ∧
        memAccesses evs = accessesOf R alt.update ∧
        (∀ k l, alt.outcome = .fault k l → ad.fault.secondstage = false ∧ ad.fault.gpcf.gpf =
            .GPCF_None)) :=
  (translateAddress_with_classV2 I hk aligned size).mono fun _ _ post => by
    obtain ⟨alt, member, events, agree, _, frame, accesses, fault⟩ := post
    exact ⟨alt, member, events, agree, frame, accesses, fault⟩

theorem translateAddressV2 {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (I : InScopeV2 s va acc c)
    (hk : TranslateKind acc.acctype)
    (aligned : Bool) (size : Int) :
    Runs (AArch64_TranslateAddress va acc aligned size) s (fun ad u =>
      let R := translate c (memOf s) (accessOf acc aligned) va
      ∃ alt ∈ R.alts, ∃ evs, Agrees s va acc c alt.outcome ad ∧ FrameUpd c.ee (leafBase acc R s) u
          evs alt.update ∧
        memAccesses evs = accessesOf R alt.update) :=
  (translateAddress_with_fault_fieldsV2 I hk aligned size).mono fun _ _ post => by
    obtain ⟨alt, member, events, agree, frame, accesses, _⟩ := post
    exact ⟨alt, member, events, agree, frame, accesses⟩

/-- THE EQUIVALENCE: `AArch64_TranslateAddress` computes the specification in scope. -/
theorem translateEquivV2 : TranslateEquivV2 := by
  intro s va acc aligned size c I
  obtain ⟨ad, s', hrun, alt, halt, evs, hag, hupd, hacc⟩ := translateAddressV2 I I.kind aligned size
  intro r
  rw [hrun]
  obtain ⟨hr, hmem, hev, hcs, hcc, hso, _⟩ := hupd
  have hlen : s.events.size = s.events.toList.length := Array.length_toList.symm
  obtain ⟨le, lc, lcy, lo⟩ := leafBase_fields acc r s
  refine ⟨alt, halt, hag, regsAfter_leafBase hr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmem, leafBase_mem]
  · rw [hev, le, hlen, List.drop_left]; exact hacc
  · rw [hev, le, hlen, List.take_left]
  · rw [hcs, lc]
  · rw [hcc, lcy]
  · rw [hso, lo]

end IsaWitness.Std.Translate.Proof
end
