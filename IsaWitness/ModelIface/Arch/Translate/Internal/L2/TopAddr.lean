/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.TopFull

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hIgp : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

/-!
# `AArch64_TranslateAddress`, and `TranslateEquiv`

`translateAddress` (SPE off, start/end markers, `FullTranslate`, the quiet debug check on the data
or the fetch
branch, RME off) for data accesses and instruction fetches, and the root `translateEquiv :
TranslateEquiv`.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

/-! ## TranslateAddress -/

theorem EvalTo.readPure {α β : Type} (r : RegisterRef Regs α) (g : α → β) {s0 : State} :
    EvalTo (PreSail.readReg r >>= fun x => (Pure.pure (g x) : SailM β)) s0 (g (r.get s0.regs)) :=
  EvalTo.bind (EvalTo.readReg r) (EvalTo.pure _)

theorem Runs.startT (tsi : TranslationStartInfo) {t : State} {P : Unit → State → Prop}
    (h : ∀ u, FrameEv t u [Event.translationStart tsi] → P () u) : Runs (start_translation tsi) t P
        :=
  ⟨(), _, rfl, h _ ⟨rfl, rfl, by simp, rfl, rfl, rfl, rfl⟩⟩

theorem Runs.endT (ad : AddressDescriptor) {t : State} {P : Unit → State → Prop}
    (h : ∀ u, FrameEv t u [Event.translationEnd ad] → P () u) : Runs (end_translation ad) t P :=
  ⟨(), _, rfl, h _ ⟨rfl, rfl, by simp, rfl, rfl, rfl, rfl⟩⟩

theorem FrameUpd.then_ev {ee : Bool} {s t u : State} {e1 e2 : List Event} {up : Option LeafUpdate}
    (h1 : FrameUpd ee s t e1 up) (h2 : FrameEv t u e2) : FrameUpd ee s u (e1 ++ e2) up := by
  obtain ⟨a1, b1, c1, d1, e1', f1, g1⟩ := h1
  obtain ⟨a2, b2, c2, d2, e2', f2, g2⟩ := h2
  exact ⟨a2.trans a1, b2.trans b1, by rw [c2, c1, List.append_assoc], d2.trans d1, e2'.trans e1',
      f2.trans f1,
    g2.trans g1⟩

theorem memAccesses_markers (tsi : TranslationStartInfo) (ad : AddressDescriptor) (evs : List Event)
    :
    memAccesses ([Event.translationStart tsi] ++ evs ++ [Event.translationEnd ad]) = memAccesses evs
        := by
  simp [memAccesses_append, memAccesses]

theorem zeroExtend_self (va : BitVec 64) : Sail.BitVec.zeroExtend va 64 = va := by
  simp [Sail.BitVec.zeroExtend]

/-- Translation agreement together with the stage and granule-protection
fields required by the abort hand-off. -/
theorem translateAddress_with_fault_fields {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c
    : Cfg}
    (I : InScope s va acc c)
    (hk : acc.acctype = AccessType.AccessType_GPR ∨ acc.acctype = AccessType.AccessType_IFETCH ∨
    acc.acctype = AccessType.AccessType_ASIMD)
    (aligned : Bool) (size : Int) :
    Runs (AArch64_TranslateAddress va acc aligned size) s (fun ad u =>
      let R := translate c (memOf s) (accessOf acc aligned) va
      ∃ alt ∈ R.alts, ∃ evs, Agrees s va acc c alt.outcome ad ∧ FrameUpd c.ee (leafBase acc R s) u
          evs alt.update ∧
        memAccesses evs = accessesOf R alt.update ∧
        (∀ k l, alt.outcome = .fault k l → ad.fault.secondstage = false ∧ ad.fault.gpcf.gpf =
            .GPCF_None)) := by
  obtain ⟨wp0, F⟩ := cfgAt_facts I.cfg
  have hcss : RegsFrameOk (CurrentSecurityState ()) s :=
    RegsFrameOk.ofEvalTo (EvalTo.ofDetH (css_det s) I.curSS rfl)
  have hreg : EvalTo (TranslationRegime acc.el) s c.regime := by
    rw [I.el0]; exact EvalTo.ofDetH (regime0_det s) F.regime rfl
  have hnv : (acc.acctype == AccessType.AccessType_NV2) = false := by
      rcases hk with h | h | h <;> rw [h] <;> rfl
  generalize hR : translate c (memOf s) (accessOf acc aligned) va = R
  have I' := I.leafBase R
  have F' := F.leafBase acc R
  have hrme : EvalTo (HaveRME ()) (leafBase acc R s) false := EvalTo.ofDetH (rme_det _) F'.rme rfl
  obtain ⟨⟨g, hg, hgq⟩, hh⟩ := I'.debugQuiet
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
  refine Runs.bind (Runs.mono (fullTranslate F I hk aligned t4 e14.1 e14.2.1) fun r u hp => ?_)
  obtain ⟨alt, halt, evs, hout, hupd, hacc⟩ := hp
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
      refine ⟨alt, halt, _, ?_, (hupd'.then_frame (g1.trans (g2.trans g3))).then_ev e4,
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
      refine ⟨alt, halt, _, ?_, (hupd'.then_frame (g2.trans (g1.trans g3))).then_ev e4,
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
    refine ⟨alt, halt, _, ?_, (hupd'.then_frame (g2.trans g3)).then_ev e4,
      by rw [memAccesses_markers, hacc], fun _ _ _ => ⟨stage, gpc⟩⟩
    rw [ho]
    exact ⟨zeroExtend_self va, hk', hl, ha⟩

theorem translateAddress {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (I : InScope s va acc c)
    (hk : acc.acctype = AccessType.AccessType_GPR ∨ acc.acctype = AccessType.AccessType_IFETCH ∨
    acc.acctype = AccessType.AccessType_ASIMD)
    (aligned : Bool) (size : Int) :
    Runs (AArch64_TranslateAddress va acc aligned size) s (fun ad u =>
      let R := translate c (memOf s) (accessOf acc aligned) va
      ∃ alt ∈ R.alts, ∃ evs, Agrees s va acc c alt.outcome ad ∧ FrameUpd c.ee (leafBase acc R s) u
          evs alt.update ∧
        memAccesses evs = accessesOf R alt.update) :=
  (translateAddress_with_fault_fields I hk aligned size).mono fun _ _ post => by
    obtain ⟨alt, member, events, agree, frame, accesses, _⟩ := post
    exact ⟨alt, member, events, agree, frame, accesses⟩

/-- The registers after translation: `InGuardedPage` for a fetch that reached a leaf (`RegsAfter`).
  -/
theorem regsAfter_leafBase {acc : AccessDescriptor} {r : Result} {s s' : State}
    (h : s'.regs = (leafBase acc r s).regs) : RegsAfter acc r s s' := by
  unfold RegsAfter
  cases hb : (acc.acctype == AccessType.AccessType_IFETCH)
  · have hf : (accessOf acc true).fetch = false := by simp only [accessOf, hb]
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    rw [h]; unfold leafBase; split
    · rw [regsAt_data hb]
    · rfl
  · have hf : (accessOf acc true).fetch = true := by simp only [accessOf, hb]
    simp only [hf, ↓reduceIte]
    split
    · rename_i d _ hl
      rw [h]; simp only [leafBase, hl, regsAt_fetch hb, igp]
    · rename_i hl
      rw [h]; simp only [leafBase, hl]

/-- THE EQUIVALENCE: `AArch64_TranslateAddress` computes the specification in scope. -/
theorem translateEquiv : TranslateEquiv := by
  intro s va acc aligned size c I
  obtain ⟨ad, s', hrun, alt, halt, evs, hag, hupd, hacc⟩ := translateAddress I I.kind aligned size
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
