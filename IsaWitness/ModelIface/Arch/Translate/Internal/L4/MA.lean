/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Defs.L4.MA
public import IsaWitness.ModelIface.Arch.Translate.Defs.L4.MA
public import IsaWitness.ModelIface.Arch.Translate.Internal.L4Stmt

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

open IsaWitness.Std.Translate.Proof (ldfAttrs ldfHints)

open IsaWitness.Std.Translate.Proof (shareRel deviceAt)

open IsaWitness.Std.Translate.Proof (normalRel)

open IsaWitness.Std.Translate.Proof (classRel)

private theorem twoBitCases (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  revert x
  decide

private theorem share_decode (sh : BitVec 2) (s : State) :
    Runs (DecodeShareability sh) s (fun m t => Frame s t ∧ shareRel sh m) := by
  rcases twoBitCases sh with rfl | rfl | rfl | rfl
  · exact Runs.pure ⟨Frame.refl _, by simp [shareRel]⟩
  · unfold DecodeShareability
    try dsimp only
    unfold ConstrainUnpredictable C47PickShareability
    try dsimp only
    refine Runs.bind (Runs.bind (Runs.bind (Runs.occLabel _ fun _ t frame => ?_)))
    rename_i label
    have quietRange : Quiet (undefined_range_at label 0 2 : SailM Int) := by
      unfold undefined_range_at
      exact Quiet.bind (Quiet.chooseAt _ _) fun _ => Quiet.pure _
    have quietRank : Quiet ((Sail.Int.toNatChecked <$> undefined_range_at label 0 2) : SailM Nat) :=
        by
      rw [map_eq_pure_bind]
      exact Quiet.bind quietRange fun _ => Quiet.pure _
    refine Runs.quiet quietRank fun rank => ?_
    refine Runs.pure ?_
    split <;> (try split) <;> exact Runs.pure ⟨frame, by simp [shareRel]⟩
  · exact Runs.pure ⟨Frame.refl _, by simp [shareRel]⟩
  · exact Runs.pure ⟨Frame.refl _, by simp [shareRel]⟩

private theorem device_decode (b : BitVec 2) : DecodeDevice b = pure (deviceAt b) := by
  rcases twoBitCases b with rfl | rfl | rfl | rfl <;> rfl

private theorem ldf_decode (n : BitVec 4) (s : State) :
    Runs (DecodeLDFAttr n) s (fun m t => Frame s t ∧ LdfRel n m) := by
  unfold DecodeLDFAttr
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun _ t frame =>
      Runs.quiet (by unfold undefined_MemAttrHints; quiet_tac) fun _ => ?_))
  have cases4 : ∀ a : BitVec 4, a = 0#4 ∨ a = 1#4 ∨ a = 2#4 ∨ a = 3#4 ∨ a = 4#4 ∨
      a = 5#4 ∨ a = 6#4 ∨ a = 7#4 ∨ a = 8#4 ∨ a = 9#4 ∨ a = 10#4 ∨ a = 11#4 ∨ a = 12#4 ∨
      a = 13#4 ∨ a = 14#4 ∨ a = 15#4 := by decide
  rcases cases4 n with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                           | rfl | rfl | rfl <;>
    exact ⟨_, _, rfl, frame, by
      refine ⟨rfl, ?_, ?_⟩
      · intro h
        first | rfl | exact (h rfl).elim
      · intro hnc hno
        first | rfl | exact (hnc rfl).elim | exact (hno rfl).elim⟩

private theorem reserved_det (a : BitVec 8) (s0 : State) :
    DetH (S1ConstrainUnpredictableRESMAIR a true) (S1ConstrainUnpredictableRESMAIR a true) s0 Eq :=
        by
  unfold S1ConstrainUnpredictableRESMAIR
  det_tac

private theorem xs_of_valid {s0 : State} {a : BitVec 8} (special : a = 0x40#8 ∨ a = 0xa0#8)
    (valid : EvalTo (S1ConstrainUnpredictableRESMAIR a true) s0 false) :
    EvalTo (HaveFeatXS ()) s0 true := by
  intro t ht
  obtain ⟨u, observed, _⟩ := valid t ht
  have equation : S1ConstrainUnpredictableRESMAIR a true t =
      .ok (!featureAt t.regs .FEAT_XS) t := by
    rcases special with rfl | rfl <;>
      simp [S1ConstrainUnpredictableRESMAIR, HaveFeatXS, feature_run, bind, EStateM.bind,
        pure, EStateM.pure, Sail.BitVec.extractLsb]
  rw [equation] at observed
  have enabled : featureAt t.regs .FEAT_XS = true := by
    cases hb : featureAt t.regs .FEAT_XS <;> simp [hb] at observed ⊢
  exact ⟨t, by rw [HaveFeatXS, feature_run, enabled], Frame.refl t⟩

private theorem mte2_of_validf0 {s0 : State}
    (valid : EvalTo (S1ConstrainUnpredictableRESMAIR 0xf0#8 true) s0 false) :
    EvalTo (HaveMTE2Ext ()) s0 true := by
  intro t ht
  obtain ⟨u, observed, frame⟩ := valid t ht
  have equation : S1ConstrainUnpredictableRESMAIR 0xf0#8 true t =
      .ok (!featureAt t.regs .FEAT_MTE2) t := by
    simp [S1ConstrainUnpredictableRESMAIR, HaveMTE2Ext, feature_run, bind, EStateM.bind,
      pure, EStateM.pure, Sail.BitVec.extractLsb]
  rw [equation] at observed
  have enabled : featureAt t.regs .FEAT_MTE2 = true := by
    cases hb : featureAt t.regs .FEAT_MTE2 <;> simp [hb] at observed ⊢
  exact ⟨t, by rw [HaveMTE2Ext, feature_run, enabled], Frame.refl t⟩

-- CORE: separate class decoding from the trailing tag/shareability updates so
-- fields still sourced from the oracle need no agreement claim.
private theorem memAttr_source (s0 : State) (w : S1TTWParams) (a : BitVec 8) (sh : BitVec 2)
    (mtx : w.mtx = 0#1) (valid : EvalTo (S1ConstrainUnpredictableRESMAIR a true) s0 false) :
    RegsRuns (S1DecodeMemAttrs a sh true w) s0 (maRel a sh) := by
  intro s hs
  change Runs _ s (fun m t => Frame s t ∧ maRel a sh m)
  obtain ⟨u, hu, fu⟩ := valid s hs
  unfold S1DecodeMemAttrs
  refine Runs.bind ⟨false, u, hu, ?_⟩
  simp only [Bool.false_eq_true, ite_false]
  refine Runs.bind (Runs.pure ?_)
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun _ t ft =>
    Runs.quiet (by unfold undefined_MemoryAttributes undefined_MemAttrHints; quiet_tac) fun _ =>
        ?_))
  have front := fu.trans ft
  have hst := front.1.trans hs
  refine Runs.bind (Runs.mono (P := fun m v => Frame s v ∧ classRel a m) ?_ ?_)
  · have nibble : (Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb a 7 4)) =
        a.extractLsb' 4 4 := rfl
    rw [nibble]
    refine Runs.ite ?_ ?_
    · intro dev
      have hd : a.extractLsb' 4 4 = 0#4 := beq_iff_eq.mp dev
      rw [device_decode]
      refine Runs.bind (Runs.pure (Runs.pure ⟨front, ?_⟩))
      simp only [classRel, hd, ite_true, true_and]
      have bit : BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access a 0]) =
          BitVec.ofBool (a.getLsbD 0) := by
        simp only [Sail.BitVec.access, Sail.BitVec.join1, getElem!_pos a 0 (by decide),
          ← BitVec.getLsbD_eq_getElem (x := a) (i := 0) (by decide), join1_ofBool]
        cases a.getLsbD 0 <;> rfl
      rw [bit]
      cases a.getLsbD 0 <;> exact ⟨rfl, rfl⟩
    · intro noDev
      have hd : a.extractLsb' 4 4 ≠ 0#4 := fun eq => noDev (beq_iff_eq.mpr eq)
      split
      · obtain ⟨v, run, fv⟩ := xs_of_valid (Or.inl rfl) valid t hst
        refine Runs.bind ⟨true, v, run, ?_⟩
        refine Runs.bind (Runs.assert rfl (Runs.pure ⟨front.trans fv, ?_⟩))
        exact ⟨rfl, rfl, rfl, rfl⟩
      · obtain ⟨v, run, fv⟩ := xs_of_valid (Or.inr rfl) valid t hst
        refine Runs.bind ⟨true, v, run, ?_⟩
        refine Runs.bind (Runs.assert rfl (Runs.pure ⟨front.trans fv, ?_⟩))
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · obtain ⟨v, run, fv⟩ := mte2_of_validf0 valid t hst
        refine Runs.bind ⟨true, v, run, ?_⟩
        refine Runs.bind (Runs.assert rfl (Runs.pure ⟨front.trans fv, ?_⟩))
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · have h40 : a ≠ 0x40#8 := by intro h; subst a; contradiction
        have ha0 : a ≠ 0xa0#8 := by intro h; subst a; contradiction
        have hf0 : a ≠ 0xf0#8 := by intro h; subst a; contradiction
        refine Runs.bind (Runs.mono (ldf_decode (a.extractLsb' 4 4) t) fun outer v ho => ?_)
        refine Runs.bind (Runs.mono (ldf_decode (a.extractLsb' 0 4) v) fun inner z hi => ?_)
        refine Runs.pure ⟨front.trans (ho.1.trans hi.1), ?_⟩
        simp only [classRel, normalRel, hd, h40, ha0, hf0, ite_false]
        rw [ho.2.1, hi.2.1, Bool.and_comm (ldfAttrs (a.extractLsb' 0 4) == MemAttr_WB)]
        split <;> exact ⟨rfl, ho.2, hi.2, rfl⟩
  · intro m v hm
    refine Runs.bind (Runs.mono (share_decode sh v) fun shv z hsh => ?_)
    refine Runs.pure ⟨hm.1.trans hsh.1, ?_⟩
    unfold maRel
    by_cases tagged : a = 0xf0#8
    · subst a
      exact ⟨hsh.2, rfl, rfl, hm.2⟩
    · have testa : (a == 0xf0#8) = false := Bool.eq_false_iff.mpr (fun h =>
        tagged (beq_iff_eq.mp h))
      simp only [testa, mtx, BitVec.reduceBEq, Bool.and_false, Bool.false_eq_true, tagged,
          ite_false]
      exact ⟨hsh.2, trivial, trivial, hm.2⟩

-- Each leaf contributes a three-bit AttrIndx. cfgAt checks that every one of
-- these bytes is admitted, so the decoder never substitutes a C27b value here.
/-- The model decodes the exact MAIR byte selected by a stage-1 leaf. -/
theorem decOk {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams}
    (hyp : L4Hyp s s0 va c wp0 w) (i : Nat) (hi : i < 8) (sh : BitVec 2) :
    RegsRuns (S1DecodeMemAttrs (mairByte w.mair i) sh true w) s0 (maRel (mairByte w.mair i) sh) :=
        by
  have zero := hyp.facts.zero
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at zero
  have fields := hyp.proj
  simp only [wpProj, Prod.mk.injEq] at fields
  obtain ⟨_, _, _, _, _, _, _, _, _, _, mair, _, _, _, _, _, mtx, _⟩ := fields
  have selected := List.all_eq_true.mp hyp.facts.mair i (List.mem_range.mpr hi)
  have observed : runVal (S1ConstrainUnpredictableRESMAIR (mairByte wp0.mair i) true) s =
      some false := beq_iff_eq.mp selected
  rw [mair]
  exact memAttr_source s0 w _ sh (mtx.trans zero.2.2.2.2.1)
    (EvalTo.ofDetH (reserved_det _ s0) observed hyp.regs)

private theorem shareRel_agree {sh : BitVec 2} {m d : Shareability}
    (hm : shareRel sh m) (hd : shareRel sh d) (allowed : sh ≠ 1#2) : m = d := by
  rcases twoBitCases sh with rfl | rfl | rfl | rfl
  · exact (hm.1 rfl).trans (hd.1 rfl).symm
  · exact (allowed rfl).elim
  · exact (hm.2.1 rfl).trans (hd.2.1 rfl).symm
  · exact (hm.2.2 rfl).trans (hd.2.2 rfl).symm

private theorem normalRel_agree {a : BitVec 8} {m d : MemoryAttributes}
    (hm : normalRel a m) (hd : normalRel a d) :
    m.memtype = .MemType_Normal ∧ d.memtype = .MemType_Normal ∧ m.xs = d.xs ∧
    m.inner.attrs = d.inner.attrs ∧ m.outer.attrs = d.outer.attrs := by
  obtain ⟨mt, hm⟩ := hm
  obtain ⟨dt, hd⟩ := hd
  refine ⟨mt, dt, ?_⟩
  by_cases h40 : a = 0x40#8
  · simp only [h40, ite_true] at hm hd
    exact ⟨hm.2.2.trans hd.2.2.symm, hm.2.1.trans hd.2.1.symm, hm.1.trans hd.1.symm⟩
  by_cases ha0 : a = 0xa0#8
  · simp only [ha0, ite_true] at hm hd
    exact ⟨hm.2.2.2.2.2.2.trans hd.2.2.2.2.2.2.symm, hm.2.1.trans hd.2.1.symm, hm.1.trans hd.1.symm⟩
  by_cases hf0 : a = 0xf0#8
  · simp only [hf0, ite_true] at hm hd
    exact ⟨hm.2.2.2.2.2.2.trans hd.2.2.2.2.2.2.symm, hm.2.1.trans hd.2.1.symm, hm.1.trans hd.1.symm⟩
  · simp only [h40, ha0, hf0, ite_false] at hm hd
    exact ⟨hm.2.2.trans hd.2.2.symm, hm.2.1.1.trans hd.2.1.1.symm, hm.1.1.trans hd.1.1.symm⟩

/-- Two decodes agree on the fields observed by `AttrsAgree`. For reserved SH,
effective shareability still agrees whenever the attributes force Outer Shareable. -/
theorem maRel_agree {a : BitVec 8} {sh : BitVec 2} {m d : MemoryAttributes}
    (hm : maRel a sh m) (hd : maRel a sh d) :
    m.memtype = d.memtype ∧ m.xs = d.xs ∧ m.tags = d.tags ∧ m.notagaccess = d.notagaccess ∧
    (d.memtype = .MemType_Device → m.device = d.device) ∧
    ((sh ≠ 1#2 ∨ d.memtype = .MemType_Device ∨
      (d.inner.attrs = MemAttr_NC ∧ d.outer.attrs = MemAttr_NC)) →
        EffectiveShareability m = EffectiveShareability d) := by
  obtain ⟨ms, mn, mg, hm⟩ := hm
  obtain ⟨ds, dn, dg, hd⟩ := hd
  by_cases device : a.extractLsb' 4 4 = 0#4
  · simp only [classRel, device, ite_true] at hm hd
    obtain ⟨mt, md, mx⟩ := hm
    obtain ⟨dt, dd, dx⟩ := hd
    refine ⟨mt.trans dt.symm, mx.trans dx.symm, mg.trans dg.symm, mn.trans dn.symm,
      fun _ => md.trans dd.symm, fun _ => ?_⟩
    simp [EffectiveShareability, mt, dt,
      show (MemType.MemType_Device == MemType.MemType_Device) = true from rfl]
  · simp only [classRel, device, ite_false] at hm hd
    obtain ⟨mt, dt, sameXs, inner, outer⟩ := normalRel_agree hm hd
    refine ⟨mt.trans dt.symm, sameXs, mg.trans dg.symm, mn.trans dn.symm, ?_, ?_⟩
    · simp [dt]
    · intro known
      unfold EffectiveShareability
      rw [mt, dt, inner, outer]
      rcases known with shKnown | dev | ⟨ncInner, ncOuter⟩
      · rw [shareRel_agree ms ds shKnown]
      · rw [dt] at dev
        cases dev
      · simp [ncInner, ncOuter]

end IsaWitness.Std.Translate.Proof
