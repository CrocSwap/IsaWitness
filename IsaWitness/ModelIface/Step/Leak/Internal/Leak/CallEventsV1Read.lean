/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CallEventsV1Lift
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleDataMemHeadVA
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleDataMemHeadVA
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleMemCallDischarge

/-!
# `CallEventsV1`: the exact explicit trace of a single-copy read on Normal write-back memory

`memSingle_read_head_va` (CycleDataMemHeadVA) gives the head of the trace of
    `AArch64_MemSingle_read__1`. On Normal
inner and outer write-back memory the model makes the access single-copy-atomic, so the explicit
    trace is exactly
one read of the whole width at `va` (`memSingle_read_trace_wb`). The proof is that one's, with the
    atomicity branch
fixed by the memory type. (On other memory types the model's byte loop logs every byte at `va`: M3.)
-/

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxHeartbeats 1500000

@[expose] public section

/-- Normal memory, inner and outer write-back. -/
def NormalWB (m : MemoryAttributes) : Prop :=
  m.memtype = .MemType_Normal ∧ m.inner.attrs = MemAttr_WB ∧ m.outer.attrs = MemAttr_WB

/-- **The Normal-WB premise (D231, M3).** At `s`, every non-faulting translation of an EL0 data
    access gives Normal
write-back memory. Translations are taken from any state with `s`'s registers and memory. -/
def UserDataWB (s : State) : Prop :=
  ∀ (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (size : Int) (u u' : State)
      (ad : AddressDescriptor),
    acc.el = EL0 → u.regs = s.regs → u.mem = s.mem →
    AArch64_TranslateAddress va acc aligned size u = .ok ad u' → IsFault ad = false → NormalWB
        ad.memattrs

end

@[expose] public section

/-- **Single-copy read, exact trace.** On Normal write-back memory, a successful release
    `AArch64_MemSingle_read__1`
logs exactly one explicit read: `(va, size)`. -/
theorem memSingle_read_trace_wb (va : BitVec 64) (size : Nat) (acc : AccessDescriptor)
    (aligned ispair : Bool) (s t : State) (v : BitVec (size * 8))
    (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc) (hrel : DataMemRelease s)
    (hwb : UserDataWB s)
    (h1 : AArch64_MemSingle_read__1 va size acc aligned ispair s = .ok v t) :
    EventsPrefix s t ∧ dataVATraceV2 (eventDelta s t) = [(some va.toNat, size, false)] := by
  unfold AArch64_MemSingle_read__1 at h1
  obtain ⟨_, s1a, oa1, h1⟩ := bind_ok_elim h1
  obtain ⟨hsz, hs1a⟩ := assert_ok_elim _ _ oa1; subst s1a
  obtain ⟨val0, s1b, ou1, h1⟩ := bind_ok_elim h1
  have hlqp_ubv : LowEqPureAction
      (do (Sail.BitVec.castWidth) <$>
       (undefined_bitvector_at (← occLabel 1631) (Sail.Int.toNatChecked (size *i 8))) : SailM
           (BitVec (size * 8))) :=
    lqp_bind (lqp_occLabel 1631) fun lbl => lqp_map _ (lqp_choose_bv lbl _)
  obtain ⟨_, he1b, _, hr1b, _, hm1b, _, _⟩ :=
    hlqp_ubv.ok (fun _ => False) s s s1b s1b val0 val0 (lowEq_refl _) ou1 ou1
  obtain ⟨lse1, s1c, ol1, h1⟩ := bind_ok_elim h1
  obtain ⟨_, he1c, _, hr1c, _, hm1c, _, _⟩ :=
    (LQPLeaf.ArmFull.Functions.HaveLSE2Ext ()).ok (fun _ => False) s1b s1b s1c s1c lse1 lse1
        (lowEq_refl _) ol1 ol1
  dsimp only at h1
  obtain ⟨s1d, _, he1d, _, hr1d, hm1d, _, h1, _⟩ :=
    jp_lse_ok_elim
      (lqp_bind (LQPLeaf.ArmFull.Functions.AllInAlignedQuantity va size 16) fun w => lqp_assert w _)
      (lqp_assert _ _) (fun _ => False) s1c s1c t t v v (lowEq_refl _) h1 h1
  obtain ⟨mte1, s1e, om1, h1⟩ := bind_ok_elim h1
  have hr1_d : s1d.regs = s.regs := hr1d.trans (hr1c.trans hr1b)
  have hm1_d : s1d.mem = s.mem := hm1d.trans (hm1c.trans hm1b)
  have he1_d : s1d.events = s.events := he1d.trans (he1c.trans he1b)
  have hlqp_mte : LowEqPureAction (do pure ((← HaveMTE2Ext ()) && acc.tagchecked)) :=
    lqp_bind (LQPLeaf.ArmFull.Functions.HaveMTE2Ext ()) fun b => lqp_pure (b && acc.tagchecked)
  obtain ⟨_, he1e, _, hr1e, _, hm1e, _, _⟩ :=
    hlqp_mte.ok (fun _ => False) s1d s1d s1e s1e mte1 mte1 (lowEq_refl _) om1 om1
  have hmte1_false : mte1 = false := by
    obtain ⟨mb, u, omb, op⟩ := bind_ok_elim om1
    obtain ⟨rfl, rfl⟩ := haveMTE2Ext_false (by rw [hr1_d]; exact hrel.ctrl.mte2Off) omb
    obtain ⟨rfl, _⟩ := pure_ok_elim op; rfl
  subst hmte1_false
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  obtain ⟨acc1', s1f, oa1', h1⟩ := bind_ok_elim h1
  obtain ⟨ha1', hs1f⟩ := pure_ok_elim oa1'; subst acc1'; subst s1f
  obtain ⟨ad1, s1g, ot1, h1⟩ := bind_ok_elim h1
  have hr1_e : s1e.regs = s.regs := hr1e.trans hr1_d
  have hm1_e : s1e.mem = s.mem := hm1e.trans hm1_d
  have he1_e : s1e.events = s.events := he1e.trans he1_d
  have hts_e : TScope s1e := tscope_of_regs_eq (dataMemRelease_tscope hrel) hr1_e
  have haux_g := translateAddress_preservesReleaseCtrl va acc aligned size ot1
  have hvad : ad1.vaddress = va := translateAddress_vaddress va acc aligned size s1e s1g ad1 ot1
  have ⟨hp_tr, hng_tr⟩ := translateAddress_nonGicNonExplicit va acc aligned size
    hel s1e s1g ad1 hts_e.1.1 hts_e.1.2 hts_e.2.1 hts_e.2.2.1 hts_e.2.2.2 ot1
  have hdv_tr : dataVATraceV2 (eventDelta s1e s1g) = [] :=
    (nonGicNonExplicit_to_dataVATraceV2_nil hng_tr
      (hrel.ctrl.noGicWalk s1e va acc aligned size ad1 s1g hm1_e hel ot1)).2.2
  have hnf1 : IsFault ad1 = false := by
    cases hf : IsFault ad1 with
    | false => rfl
    | true =>
      rw [hf] at h1; simp only [↓reduceIte] at h1
      obtain ⟨_, _, hab, _⟩ := bind_ok_elim h1
      exact (abort_noOk _ _ _ _ _ hab).elim
  rw [hnf1] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
  obtain ⟨tme1, s1i, otme1, h1⟩ := bind_ok_elim h1
  obtain ⟨rfl, hs1i⟩ := haveTME_false (by rw [featureAt_congr haux_g.1,
                                              featureAt_congr (congrArg Regs.FeatureImpl hr1_e)];
                                              exact hrel.ctrl.tmeOff) otme1; subst s1i
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  obtain ⟨mte1b, s1j, om1b, h1⟩ := bind_ok_elim h1
  have hmte1b : mte1b = false ∧ s1j = s1g := by
    obtain ⟨mb, u, omb, op⟩ := bind_ok_elim om1b
    obtain ⟨rfl, rfl⟩ := haveMTE2Ext_false (by rw [featureAt_congr haux_g.1,
                                                   featureAt_congr
                                                     (congrArg Regs.FeatureImpl hr1_e)]; exact
                                                     hrel.ctrl.mte2Off) omb
    obtain ⟨rfl, rfl⟩ := pure_ok_elim op; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, hs1j⟩ := hmte1b; subst s1j
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  obtain ⟨spe1, s1k, ospe1, h1⟩ := bind_ok_elim h1
  obtain ⟨rfl, hs1k⟩ := readReg_speInFlight_false (by rw [haux_g.2,
                                                          hr1_e]; exact hrel.ctrl.speNotInFlight)
                                                          ospe1; subst s1k
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  have hG_off := hrel.ctrl.noGicTrans s1e va acc aligned size ad1 s1g hm1_e hel ot1
  have hU_off := hrel.ctrl.noUartTrans s1e va acc aligned size ad1 s1g hm1_e hel ot1
  have hG0 : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad1.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false := by
    simpa [bv_addInt_zero] using hG_off 0 (by omega) (by omega)
  have hU0 : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad1.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false := by
    simpa [bv_addInt_zero] using hU_off 0 (by omega) (by omega)
  -- Peel at0, at1, ms0 (all LowEqPureAction)
  obtain ⟨at0, s1l, oat0, h1⟩ := bind_ok_elim h1
  obtain ⟨_, he_at0, _, _, _, _, _, _⟩ :=
    (lqp_bind (lqp_occLabel 1632) fun l => lqp_choose_bool l).ok
        (fun _ => False) s1g s1g s1l s1l at0 at0 (lowEq_refl _) oat0 oat0
  have hlqp_atomic : LowEqPureAction
      (if (((BEq.beq ad1.memattrs.memtype MemType.MemType_Normal) &&
            (ad1.memattrs.inner.attrs == MemAttr_WB)) && (ad1.memattrs.outer.attrs == MemAttr_WB))
      then (pure true : SailM Bool)
      else
        if ((((acc.exclusive || acc.atomicop) || acc.acqsc) || acc.acqpc) || acc.relsc)
        then
          (do
            let w__13 ← (if (! aligned) then
                         (do let w__12 ← ConstrainUnpredictableBool
                          Unpredictable.Unpredictable_MISALIGNEDATOMIC
                          pure (! w__12)) else pure false)
            if w__13 then (do let w__14 ← AlignmentFault acc; AArch64_Abort va w__14; pure at0) else
              pure true)
        else
          if aligned then pure (! ispair) else __IMPDEF_boolean "FEAT_LSE2: access is atomic") := by
    split
    · exact lqp_pure true
    · split
      · refine lqp_bind ?_ fun w13 => ?_
        · split
          · exact lqp_bind (LQPLeaf.ArmFull.Functions.ConstrainUnpredictableBool _) fun b => lqp_pure (! b)
          · exact lqp_pure false
        · split
          · exact ⟨(fun _ _ _ _ _ _ _ _ h1 _ => by
              obtain ⟨_, _, _, ha⟩ := bind_ok_elim h1
              obtain ⟨_, _, hab, _⟩ := bind_ok_elim ha
              exact (abort_noOk _ _ _ _ _ hab).elim), trivial⟩
          · exact lqp_pure true
      · split
        · exact lqp_pure (! ispair)
        · exact lqp_impdef_lse2
  obtain ⟨at1, s1m, oat1, h1⟩ := bind_ok_elim h1
  obtain ⟨_, he_at1, _, _, _, _, _, _⟩ :=
    hlqp_atomic.ok (fun _ => False) s1l s1l s1m s1m at1 at1 (lowEq_refl _) oat1 oat1
  obtain ⟨ms0, s1n, oms0, h1⟩ := bind_ok_elim h1
  obtain ⟨_, he_ms0, _, _, _, _, _, _⟩ :=
    (lqp_bind (lqp_occLabel 1633) fun l => lqp_undefined_PhysMemRetStatus l).ok
        (fun _ => False) s1m s1m s1n s1n ms0 ms0 (lowEq_refl _) oms0 oms0
  have he_pre : s1n.events = s1g.events := he_ms0.trans (he_at1.trans he_at0)
  have h_ep_sn : EventsPrefix s s1n :=
    ((EventsPrefix.of_eq he1_e).trans hp_tr).trans (EventsPrefix.of_eq he_pre)
  have hdv_sn : dataVATraceV2 (eventDelta s s1n) = [] := by
    have : eventDelta s s1n = eventDelta s1e s1g := by simp [eventDelta, he1_e, he_pre]
    rw [this]; exact hdv_tr
  have hat1 : at1 = true := by
    obtain ⟨hn, hi, ho⟩ := hwb va acc aligned size s1e s1g ad1 hel hr1_e hm1_e ot1 hnf1
    simp only [hn, hi, ho] at oat1
    simp at oat1
    obtain ⟨h, _⟩ := pure_ok_elim oat1
    exact h
  subst hat1
  obtain ⟨pr1, s1p, opm1, h1⟩ := bind_ok_elim h1
  simp only [Functor.map, EStateM.map] at opm1
  cases op1 : PhysMemRead ad1 size acc none s1n with
  | error _ _ => rw [op1] at opm1; cases opm1
  | ok rv1 u1 =>
    rw [op1] at opm1; cases opm1
    obtain ⟨hret1, hp_pm1, hdv_pm1⟩ :=
      physMemRead_nonGic_head_va ad1 size acc none hrelAcc hG0 hU0 s1n s1p rv1.1 rv1.2 op1
    dsimp +zeta only at h1
    rw [hret1, isFault2_none] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
    obtain ⟨_, rfl⟩ := pure_ok_elim h1
    refine ⟨h_ep_sn.trans hp_pm1, ?_⟩
    rw [eventDelta_concat h_ep_sn hp_pm1, dataVATraceV2_append, hdv_sn, List.nil_append, hdv_pm1,
        hvad]


/-- **Single-copy write, exact trace.** On Normal write-back memory, a successful release
    `AArch64_MemSingle_set__1`
logs exactly one explicit write: `(va, size)`. -/
theorem memSingle_set_trace_wb (va : BitVec 64) (size : Nat) (acc : AccessDescriptor)
    (aligned ispair : Bool) (v : BitVec (size * 8)) (s t : State)
    (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc) (hrel : DataMemRelease s)
    (hwb : UserDataWB s)
    (h1 : AArch64_MemSingle_set__1 va size acc aligned ispair v s = .ok () t) :
    EventsPrefix s t ∧ dataVATraceV2 (eventDelta s t) = [(some va.toNat, size, true)] := by
  unfold AArch64_MemSingle_set__1 at h1
  obtain ⟨_, s1a, oa1, h1⟩ := bind_ok_elim h1
  obtain ⟨hsz, hs1a⟩ := assert_ok_elim _ _ oa1; subst s1a
  obtain ⟨lse1, s1c, ol1, h1⟩ := bind_ok_elim h1
  obtain ⟨_, he1c, _, hr1c, _, hm1c, _, _⟩ :=
    (LQPLeaf.ArmFull.Functions.HaveLSE2Ext ()).ok (fun _ => False) s s s1c s1c lse1 lse1
        (lowEq_refl _) ol1 ol1
  dsimp only at h1
  obtain ⟨s1d, _, he1d, _, hr1d, hm1d, _, h1, _⟩ :=
    jp_lse_ok_elim
      (lqp_bind (LQPLeaf.ArmFull.Functions.AllInAlignedQuantity va size 16) fun w => lqp_assert w _)
      (lqp_assert _ _) (fun _ => False) s1c s1c t t () () (lowEq_refl _) h1 h1
  obtain ⟨mte1, s1e, om1, h1⟩ := bind_ok_elim h1
  have hr1_d : s1d.regs = s.regs := hr1d.trans hr1c
  have hm1_d : s1d.mem = s.mem := hm1d.trans hm1c
  have he1_d : s1d.events = s.events := he1d.trans he1c
  have hlqp_mte : LowEqPureAction (do pure ((← HaveMTE2Ext ()) && acc.tagchecked)) :=
    lqp_bind (LQPLeaf.ArmFull.Functions.HaveMTE2Ext ()) fun b => lqp_pure (b && acc.tagchecked)
  obtain ⟨_, he1e, _, hr1e, _, hm1e, _, _⟩ :=
    hlqp_mte.ok (fun _ => False) s1d s1d s1e s1e mte1 mte1 (lowEq_refl _) om1 om1
  have hmte1_false : mte1 = false := by
    obtain ⟨mb, u, omb, op⟩ := bind_ok_elim om1
    obtain ⟨rfl, rfl⟩ := haveMTE2Ext_false (by rw [hr1_d]; exact hrel.ctrl.mte2Off) omb
    obtain ⟨rfl, _⟩ := pure_ok_elim op; rfl
  subst hmte1_false
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  obtain ⟨acc1', s1f, oa1', h1⟩ := bind_ok_elim h1
  obtain ⟨ha1', hs1f⟩ := pure_ok_elim oa1'; subst acc1'; subst s1f
  obtain ⟨ad1, s1g, ot1, h1⟩ := bind_ok_elim h1
  have hr1_e : s1e.regs = s.regs := hr1e.trans hr1_d
  have hm1_e : s1e.mem = s.mem := hm1e.trans hm1_d
  have he1_e : s1e.events = s.events := he1e.trans he1_d
  have hts_e : TScope s1e := tscope_of_regs_eq (dataMemRelease_tscope hrel) hr1_e
  have haux_g := translateAddress_preservesReleaseCtrl va acc aligned size ot1
  have hvad : ad1.vaddress = va := translateAddress_vaddress va acc aligned size s1e s1g ad1 ot1
  have ⟨hp_tr, hng_tr⟩ := translateAddress_nonGicNonExplicit va acc aligned size
    hel s1e s1g ad1 hts_e.1.1 hts_e.1.2 hts_e.2.1 hts_e.2.2.1 hts_e.2.2.2 ot1
  have hdv_tr : dataVATraceV2 (eventDelta s1e s1g) = [] :=
    (nonGicNonExplicit_to_dataVATraceV2_nil hng_tr
      (hrel.ctrl.noGicWalk s1e va acc aligned size ad1 s1g hm1_e hel ot1)).2.2
  have hnf1 : IsFault ad1 = false := by
    cases hf : IsFault ad1 with
    | false => rfl
    | true =>
      rw [hf] at h1; simp only [↓reduceIte] at h1
      obtain ⟨_, _, hab, _⟩ := bind_ok_elim h1
      exact (abort_noOk _ _ _ _ _ hab).elim
  rw [hnf1] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
  obtain ⟨tme1, s1i, otme1, h1⟩ := bind_ok_elim h1
  obtain ⟨rfl, hs1i⟩ := haveTME_false (by rw [featureAt_congr haux_g.1,
                                              featureAt_congr (congrArg Regs.FeatureImpl hr1_e)];
                                              exact hrel.ctrl.tmeOff) otme1; subst s1i
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  obtain ⟨mte1b, s1j, om1b, h1⟩ := bind_ok_elim h1
  have hmte1b : mte1b = false ∧ s1j = s1g := by
    obtain ⟨mb, u, omb, op⟩ := bind_ok_elim om1b
    obtain ⟨rfl, rfl⟩ := haveMTE2Ext_false (by rw [featureAt_congr haux_g.1,
                                                   featureAt_congr
                                                     (congrArg Regs.FeatureImpl hr1_e)]; exact
                                                     hrel.ctrl.mte2Off) omb
    obtain ⟨rfl, rfl⟩ := pure_ok_elim op; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, hs1j⟩ := hmte1b; subst s1j
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  obtain ⟨spe1, s1k, ospe1, h1⟩ := bind_ok_elim h1
  obtain ⟨rfl, hs1k⟩ := readReg_speInFlight_false (by rw [haux_g.2,
                                                          hr1_e]; exact hrel.ctrl.speNotInFlight)
                                                          ospe1; subst s1k
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  have hG_off := hrel.ctrl.noGicTrans s1e va acc aligned size ad1 s1g hm1_e hel ot1
  have hU_off := hrel.ctrl.noUartTrans s1e va acc aligned size ad1 s1g hm1_e hel ot1
  have hG0 : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad1.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false := by
    simpa [bv_addInt_zero] using hG_off 0 (by omega) (by omega)
  have hU0 : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad1.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false := by
    simpa [bv_addInt_zero] using hU_off 0 (by omega) (by omega)
  -- Peel ms0, at0, at1 (all LowEqPureAction)
  obtain ⟨ms0, s1l, oms0, h1⟩ := bind_ok_elim h1
  obtain ⟨_, he_ms0, _, _, _, _, _, _⟩ :=
    (lqp_bind (lqp_occLabel 1636) fun l => lqp_undefined_PhysMemRetStatus l).ok
        (fun _ => False) s1g s1g s1l s1l ms0 ms0 (lowEq_refl _) oms0 oms0
  obtain ⟨at0, s1m, oat0, h1⟩ := bind_ok_elim h1
  obtain ⟨_, he_at0, _, _, _, _, _, _⟩ :=
    (lqp_bind (lqp_occLabel 1637) fun l => lqp_choose_bool l).ok
        (fun _ => False) s1l s1l s1m s1m at0 at0 (lowEq_refl _) oat0 oat0
  have hlqp_atomic : LowEqPureAction
      (if (((BEq.beq ad1.memattrs.memtype MemType.MemType_Normal) &&
            (ad1.memattrs.inner.attrs == MemAttr_WB)) && (ad1.memattrs.outer.attrs == MemAttr_WB))
      then (pure true : SailM Bool)
      else
        if ((((acc.exclusive || acc.atomicop) || acc.acqsc) || acc.acqpc) || acc.relsc)
        then
          (do
            let w__13 ← (if (! aligned) then
                         (do let w__12 ← ConstrainUnpredictableBool
                          Unpredictable.Unpredictable_MISALIGNEDATOMIC
                          pure (! w__12)) else pure false)
            if w__13 then (do let w__14 ← AlignmentFault acc; AArch64_Abort va w__14; pure at0) else
              pure true)
        else
          if aligned then pure (! ispair) else __IMPDEF_boolean "FEAT_LSE2: access is atomic") := by
    split
    · exact lqp_pure true
    · split
      · refine lqp_bind ?_ fun w13 => ?_
        · split
          · exact lqp_bind (LQPLeaf.ArmFull.Functions.ConstrainUnpredictableBool _) fun b => lqp_pure (! b)
          · exact lqp_pure false
        · split
          · exact ⟨(fun _ _ _ _ _ _ _ _ h1 _ => by
              obtain ⟨_, _, _, ha⟩ := bind_ok_elim h1
              obtain ⟨_, _, hab, _⟩ := bind_ok_elim ha
              exact (abort_noOk _ _ _ _ _ hab).elim), trivial⟩
          · exact lqp_pure true
      · split
        · exact lqp_pure (! ispair)
        · exact lqp_impdef_lse2
  obtain ⟨at1, s1n, oat1, h1⟩ := bind_ok_elim h1
  obtain ⟨_, he_at1, _, _, _, _, _, _⟩ :=
    hlqp_atomic.ok (fun _ => False) s1m s1m s1n s1n at1 at1 (lowEq_refl _) oat1 oat1
  have he_pre : s1n.events = s1g.events := he_at1.trans (he_at0.trans he_ms0)
  have h_ep_sn : EventsPrefix s s1n :=
    ((EventsPrefix.of_eq he1_e).trans hp_tr).trans (EventsPrefix.of_eq he_pre)
  have hdv_sn : dataVATraceV2 (eventDelta s s1n) = [] := by
    have : eventDelta s s1n = eventDelta s1e s1g := by simp [eventDelta, he1_e, he_pre]
    rw [this]; exact hdv_tr
  have hat1 : at1 = true := by
    obtain ⟨hn, hi, ho⟩ := hwb va acc aligned size s1e s1g ad1 hel hr1_e hm1_e ot1 hnf1
    simp only [hn, hi, ho] at oat1
    simp at oat1
    obtain ⟨h, _⟩ := pure_ok_elim oat1
    exact h
  subst hat1
  obtain ⟨ret1, s1p, opm1, h1⟩ := bind_ok_elim h1
  obtain ⟨hret1, hp_pm1, hdv_pm1⟩ :=
    physMemWrite_nonGic_head_va ad1 size acc none _ hrelAcc hG0 hU0 s1n s1p ret1 opm1
  rw [hret1, isFault2_none] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
  obtain ⟨_, rfl⟩ := pure_ok_elim h1
  refine ⟨h_ep_sn.trans hp_pm1, ?_⟩
  rw [eventDelta_concat h_ep_sn hp_pm1, dataVATraceV2_append, hdv_sn, List.nil_append, hdv_pm1,
      hvad]

end

end IsaWitness.Std.Leak
