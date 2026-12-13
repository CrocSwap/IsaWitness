/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Defs.L4.OP
public import IsaWitness.ModelIface.Arch.Translate.Defs.L4.OP
public import IsaWitness.ModelIface.Arch.Translate.Internal.L4Stmt

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

-- CORE: isolate the three-bit AP update from the descriptor and from permission queries.
private theorem effectiveAP_bits (ap : BitVec 3) (bits : BitVec 2) (db : Bool) :
    let direct := Sail.BitVec.updateSubrange ap 2 1 bits
    let effective := if db then BitVec.update direct 2 (Bit 0#1) else direct
    (Sail.BitVec.extractLsb effective 2 1).toNat =
      if db then bits.toNat &&& 1 else bits.toNat := by
  revert ap bits db
  decide

private theorem effectiveAP_descriptor (c : Cfg) (ap : BitVec 3) (d : BitVec 64) :
    let direct := Sail.BitVec.updateSubrange ap 2 1 (Sail.BitVec.extractLsb d 7 6)
    let effective := if c.dbmWritable d.toNat then BitVec.update direct 2 (Bit 0#1) else direct
    (Sail.BitVec.extractLsb effective 2 1).toNat =
      if c.dbmWritable d.toNat then field d.toNat 7 6 &&& 1 else field d.toNat 7 6 := by
  simpa only [sextract_toNat, field, Nat.shiftRight_eq_div_pow] using
    effectiveAP_bits ap (Sail.BitVec.extractLsb d 7 6) (c.dbmWritable d.toNat)

private theorem outputPerm_source (p : Permissions) (d : BitVec 64)
    (regime : Regime) (w : S1TTWParams) (s0 : State) (hd128 : w.d128 = 0#1) (pie : w.pie = 0#1)
    (unp : HasUnprivileged regime = true)
    (gate : EvalTo (if regime == Regime.Regime_EL10 then EL2Enabled () else pure false) s0 false)
    (po : RegsFrameOk (AArch64_S1POEnabled regime) s0)
    (e0po : RegsFrameOk (AArch64_S1E0POEnabled regime w.nv1) s0) :
    RegsRuns (AArch64_S1ApplyOutputPerms p d regime w) s0
      (outputPermFields (outputPermAt (w.ha == 1#1 && w.hd == 1#1 && d.getLsbD 51) p d)) := by
  change RegsRuns _ _ (fun q => outputPermFields _ q)
  intro s hs
  change Runs _ s (fun q t => Frame s t ∧ outputPermFields _ q)
  unfold AArch64_S1ApplyOutputPerms
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun _ t1 f1 =>
      Runs.quiet (by quiet_tac) fun _ => ?_))
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun _ t2 f2 =>
      Runs.quiet (by quiet_tac) fun _ => ?_))
  have front := f1.trans f2
  have hs2 := front.1.trans hs
  obtain ⟨u, hr, hf⟩ := gate t2 hs2
  have frame := front.trans hf
  have hsu := frame.1.trans hs
  simp only [pie, BitVec.reduceBEq, Bool.false_eq_true, ite_false]
  refine Runs.bind (Runs.bind ⟨false, u, ?_, ?_⟩)
  · by_cases h : (regime == Regime.Regime_EL10) = true
    · simp only [h, ite_true] at hr ⊢
      simp only [bind, EStateM.bind, hr, Bool.false_and]
      rfl
    · simp only [h] at hr ⊢
      change EStateM.Result.ok false t2 = EStateM.Result.ok false u at hr
      cases hr
      rfl
  · simp only [Bool.false_eq_true, ite_false, unp, ite_true]
    refine Runs.bind (Runs.bind (Runs.assert rfl (Runs.bind (Runs.assert rfl (Runs.pure ?_)))))
    refine Runs.bind (Runs.assert rfl (Runs.pure ?_))
    simp only [bit_access d 53 (by decide), bit_access d 54 (by decide), bit_access d 51 (by
        decide),
      show ∀ b : Bool, (BitVec.ofBool b == 1#1) = b by decide]
    refine Runs.bind (Runs.regsFrameOk po hsu fun pe tp fp => ?_)
    refine Runs.bind (Runs.regsFrameOk e0po (fp.1.trans hsu) fun e te fe => ?_)
    have allFrames := frame.trans (fp.trans fe)
    apply Runs.ite
    · intro _
      simp only [hd128, BitVec.reduceBEq, Bool.false_eq_true, ite_false]
      refine Runs.bind (Runs.assert rfl (Runs.pure ⟨allFrames, ?_⟩))
      unfold outputPermAt
      split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro _
      exact Runs.pure ⟨allFrames, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

private theorem readFrame {α : Type} (reg : RegisterRef Regs α) (s0 : State) :
    RegsFrameOk (PreSail.readReg reg : SailM α) s0 :=
  fun t _ => ⟨reg.get t.regs, t, rfl, Frame.refl t⟩

private theorem frameBind {α β : Type} {m : SailM α} {f : α → SailM β} {s0 : State}
    (h : RegsFrameOk m s0) (k : ∀ a, RegsFrameOk (f a) s0) : RegsFrameOk (m >>= f) s0 := by
  intro t ht
  obtain ⟨a, u, ru, hu⟩ := h t ht
  obtain ⟨b, v, rv, hv⟩ := k a u (hu.1.trans ht)
  exact ⟨b, v, by simp only [bind, EStateM.bind, ru, rv], hu.trans hv⟩

private theorem frameBindVal {α β : Type} {m : SailM α} {f : α → SailM β} {s0 : State} {a : α}
    (h : EvalTo m s0 a) (k : RegsFrameOk (f a) s0) : RegsFrameOk (m >>= f) s0 := by
  intro t ht
  obtain ⟨u, ru, hu⟩ := h t ht
  obtain ⟨b, v, rv, hv⟩ := k u (hu.1.trans ht)
  exact ⟨b, v, by simp only [bind, EStateM.bind, ru, rv], hu.trans hv⟩

private theorem frameOfEvalTo {α : Type} {m : SailM α} {s0 : State} {a : α}
    (h : EvalTo m s0 a) : RegsFrameOk m s0 :=
  fun t ht => let ⟨u, run, frame⟩ := h t ht; ⟨a, u, run, frame⟩

private theorem featureFrame (f : Feature) (s0 : State) :
    RegsFrameOk (IsFeatureImplemented f) s0 := by
  unfold IsFeatureImplemented
  exact frameBind (readFrame _ _) fun _ t _ => ⟨_, t, rfl, Frame.refl t⟩

private theorem haveEL3Frame (s0 : State) : RegsFrameOk (HaveEL EL3) s0 := by
  unfold HaveEL
  simp only [EL0, EL1, EL2, EL3, BitVec.reduceBEq, Bool.or_self, Bool.false_eq_true, ite_false]
  refine frameBind (featureFrame _ _) fun a => ?_
  split
  · exact fun t _ => ⟨true, t, rfl, Frame.refl t⟩
  · exact featureFrame _ _

local macro "overlay_frame" "(" leaf:tacticSeq ")" : tactic => `(tactic| repeat (first
  | $leaf:tacticSeq
  | exact readFrame _ _ | exact featureFrame _ _ | exact haveEL3Frame _
  | exact fun t _ => ⟨_, t, rfl, Frame.refl t⟩
  | split | refine frameBind ?_ (fun _ => ?_)))

private theorem tcr2EL20Frame {s0 : State} {e : Bool} (obs : EvalTo (EL2Enabled ()) s0 e) :
    RegsFrameOk (IsTCR2EL2Enabled ()) s0 := by
  unfold IsTCR2EL2Enabled HaveFeatTCR2
  overlay_frame (exact frameOfEvalTo obs)

private theorem tcr2EL10Frame {s0 : State} (off : EvalTo (EL2Enabled ()) s0 false) :
    RegsFrameOk (IsTCR2EL1Enabled ()) s0 := by
  unfold IsTCR2EL1Enabled HaveFeatTCR2
  overlay_frame (refine frameBindVal off ?_; exact fun t _ => ⟨_, t, rfl, Frame.refl t⟩)

private theorem overlayQueryFrames {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams}
    (hyp : L4Hyp s s0 va c wp0 w) :
    RegsFrameOk (AArch64_S1POEnabled c.regime) s0 ∧
    RegsFrameOk (AArch64_S1E0POEnabled c.regime w.nv1) s0 := by
  obtain ⟨e, obs, gate⟩ := hyp.facts.el2
  have eval := EvalTo.ofDetH (el2Enabled_det s0) obs hyp.regs
  have hv1 := hyp.facts.v1
  cases reg : c.regime <;> simp only [reg, isV1Regime, Bool.false_eq_true] at hv1
  · constructor
    · unfold AArch64_S1POEnabled HaveS1POExt
      dsimp only
      overlay_frame (exact tcr2EL20Frame eval)
    · unfold AArch64_S1E0POEnabled HaveS1POExt
      simp only [show HasUnprivileged Regime.Regime_EL20 = true from rfl]
      change RegsFrameOk ((pure () : SailM Unit) >>= _) s0
      simp only [pure_bind]
      overlay_frame (exact tcr2EL20Frame eval)
  · have off : e = false := by simpa [reg, isEL10] using gate
    have evalFalse : EvalTo (EL2Enabled ()) s0 false := off ▸ eval
    constructor
    · unfold AArch64_S1POEnabled HaveS1POExt
      dsimp only
      overlay_frame (exact tcr2EL10Frame evalFalse)
    · unfold AArch64_S1E0POEnabled HaveS1POExt
      simp only [show HasUnprivileged Regime.Regime_EL10 = true from rfl]
      change RegsFrameOk ((pure () : SailM Unit) >>= _) s0
      simp only [pure_bind]
      overlay_frame (exact tcr2EL10Frame evalFalse)

private theorem el2Gate_of_cfg {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams}
    (hyp : L4Hyp s s0 va c wp0 w) :
    EvalTo (if c.regime == Regime.Regime_EL10 then EL2Enabled () else pure false) s0 false := by
  split
  · rename_i h
    obtain ⟨e, obs, off⟩ := hyp.facts.el2
    have compare : (c.regime == Regime.Regime_EL10) = isEL10 c.regime := by
      cases c.regime <;> rfl
    rw [compare] at h
    have eo : e = false := by simpa [h] using off
    exact EvalTo.ofDetH (el2Enabled_det s0) (eo ▸ obs) hyp.regs
  · exact EvalTo.pure false

/-- The observed walk parameters supply the direct-permission controls for an EL0 leaf. -/
theorem opOk {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams}
    (hyp : L4Hyp s s0 va c wp0 w) (p : Permissions) (d : BitVec 64) :
    RegsRuns (AArch64_S1ApplyOutputPerms p d c.regime w) s0 (opRel c p d) := by
  have zero := hyp.facts.zero
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at zero
  have fields := hyp.proj
  simp only [wpProj, Prod.mk.injEq] at fields
  obtain ⟨_, _, _, _, _, _, ha, hd, _, _, _, _, d128, _, pie, _⟩ := fields
  have hv1 := hyp.facts.v1
  have unp : HasUnprivileged c.regime = true := by
    cases hg : c.regime <;> simp [hg, isV1Regime] at hv1 <;> rfl
  have dbm : (w.ha == 1#1 && w.hd == 1#1 && d.getLsbD 51) = c.dbmWritable d.toNat := by
    rw [Cfg.dbmWritable, hyp.facts.ha, hyp.facts.hd, ha, hd, BitVec.testBit_toNat]
  obtain ⟨po, e0po⟩ := overlayQueryFrames hyp
  unfold opRel
  rw [← dbm]
  exact outputPerm_source p d c.regime w s0 (d128.trans zero.1) (pie.trans zero.2.2.1)
    unp (el2Gate_of_cfg hyp) po e0po

theorem opRel_effectiveAP {c : Cfg} {p q : Permissions} {d : BitVec 64} (h : opRel c p d q) :
    (Sail.BitVec.extractLsb q.ap 2 1).toNat =
      (if c.dbmWritable d.toNat then field d.toNat 7 6 &&& 1 else field d.toNat 7 6) := by
  change outputPermFields _ _ at h
  rw [h.1]
  cases dbm : c.dbmWritable d.toNat <;>
    simpa only [outputPermAt, dbm, Bool.false_eq_true, ite_false, ite_true] using
      effectiveAP_descriptor c p.ap d

end IsaWitness.Std.Translate.Proof
