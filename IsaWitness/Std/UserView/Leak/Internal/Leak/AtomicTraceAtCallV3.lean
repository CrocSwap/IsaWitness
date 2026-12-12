/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Mem
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Lift
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Mem
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMemHeadVA
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischarge

public import IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1R
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1R
import all IsaWitness.Std.Arch.Memory.Internal.Atomic

public import IsaWitness.Std.UserView.Leak.Internal.Leak.SvePhysicalTrace
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxHeartbeats 1500000
private theorem write_exact3 {acc : AccessDescriptor} (h : Translate.DataKind acc.acctype)
    {ti : Option TranslationInfo} {n : Nat} {va : BitVec 64} {pa : BitVec 56} {v : BitVec (8 * n)} :
    dataVATraceV3 [.memWrite (write_request acc ti n va pa v).pa.toNat n
      ((write_request acc ti n va pa v).va.map (·.toNat))
      (write_request acc ti n va pa v).access_kind
      (write_request acc ti n va pa v).value
      (write_request acc ti n va pa v).tag] = [(some va.toNat, n, true)] := by
  rcases h with h | h | h <;>
    simp [write_request, AccessDescriptor_to_Access_kind, h, dataVATraceV3, isExplicitV3]

private theorem ite_write_exact3 (cond : Bool) (m : SailM Unit) (s t : State) (L : List (Option Nat × Nat × Bool))
    (h : (if cond then m else pure ()) s = .ok () t)
    (hm : cond = true → m s = .ok () t → EventsPrefix s t ∧ t.regs = s.regs ∧ dataVATraceV3 (eventDelta s t) = L) :
    EventsPrefix s t ∧ t.regs = s.regs ∧ dataVATraceV3 (eventDelta s t) = (if cond then L else []) := by
  cases cond with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨_, rfl⟩ := pure_ok_elim h
    exact ⟨EventsPrefix.refl _, rfl, by simp [eventDelta, dataVATraceV3_nil]⟩
  | true =>
    simp only [↓reduceIte] at h ⊢
    exact hm rfl h

public section

/-- V3 variant of the atomic trace proof from CallEventsV1R. Only the one
translation reached by this call needs a walk trace and an ordinary RAM page. -/
theorem atomic_trace_at_callV3 {k : Nat} (va : BitVec 64) (cmp op : BitVec k) (acc : AccessDescriptor)
    (hrelAcc : Translate.DataKind acc.acctype)
    (s t : State) (v : BitVec k)
    (noMte : featureAt s.regs .FEAT_MTE2 = false)
    (noStoreOnly : featureAt s.regs .FEAT_MTE_STORE_ONLY = false)
    (noSpe : Register.SPESampleInFlight.get s.regs = false)
    (walk : ∀ (u m : State) (ad : AddressDescriptor), u.regs = s.regs → u.mem = s.mem →
      AArch64_TranslateAddress va acc (IsAligned__1 va (Sail.Int.toNatChecked (Int.ediv (Sail.BitVec.length op) 8) : Nat)) (Sail.BitVec.length op) u = .ok ad m →
      IsFault ad = false → EventsPrefix u m ∧ dataVATraceV3 (eventDelta u m) = [] ∧
        Translate.isMMIO ad.paddress.address.toNat = false)
    (h1 : MemAtomic va cmp op acc s = .ok v t) :
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) =
      (some va.toNat, Sail.Int.toNatChecked (Int.ediv (Sail.BitVec.length op) 8), false) ::
        (if atomicCmpFail acc.modop cmp v then [] else [(some va.toNat, Sail.Int.toNatChecked (Int.ediv (Sail.BitVec.length op) 8), true)]) := by
  unfold MemAtomic at h1
  obtain ⟨_, s1a, oa1, h1⟩ := bind_ok_elim h1
  obtain ⟨_, hs1a⟩ := assert_ok_elim _ _ oa1; subst s1a
  obtain ⟨_, s1b, oa2, h1⟩ := bind_ok_elim h1
  obtain ⟨_, hs1b⟩ := assert_ok_elim _ _ oa2; subst s1b
  obtain ⟨_, s1c, ou1, h1⟩ := bind_ok_elim h1
  have hlqp_ov : LowEqPureAction
      (do (Sail.BitVec.castWidth) <$> (undefined_bitvector_at (← occLabel 1654) (Sail.Int.toNatChecked (Sail.BitVec.length op))) : SailM (BitVec k)) :=
    lqp_bind (lqp_occLabel 1654) fun l => lqp_map _ (lqp_choose_bv l _)
  obtain ⟨_, he1c1, _, hr1c1, _, hm1c1, _, _⟩ := hlqp_ov.ok (fun _ => False) s s s1c s1c _ _ (lowEq_refl _) ou1 ou1
  obtain ⟨_, s1c2, ou2, h1⟩ := bind_ok_elim h1
  have hlqp_nv : LowEqPureAction
      (do (Sail.BitVec.castWidth) <$> (undefined_bitvector_at (← occLabel 1655) (Sail.Int.toNatChecked (Sail.BitVec.length op))) : SailM (BitVec k)) :=
    lqp_bind (lqp_occLabel 1655) fun l => lqp_map _ (lqp_choose_bv l _)
  obtain ⟨_, he1c2, _, hr1c2, _, hm1c2, _, _⟩ := hlqp_nv.ok (fun _ => False) s1c s1c s1c2 s1c2 _ _ (lowEq_refl _) ou2 ou2
  have he1d : s1c2.events = s.events := he1c2.trans he1c1
  have hr1d : s1c2.regs = s.regs := hr1c2.trans hr1c1
  have hm1d : s1c2.mem = s.mem := hm1c2.trans hm1c1
  by_cases htriv : True
  · obtain ⟨mte, s1e, omte, h1⟩ := bind_ok_elim h1
    have hlqp_mte : LowEqPureAction (do pure ((← HaveMTE2Ext ()) && acc.tagchecked)) :=
      lqp_bind (LQPLeaf.ArmFull.Functions.HaveMTE2Ext ()) fun b => lqp_pure (b && acc.tagchecked)
    obtain ⟨_, he1e, _, hr1e, _, hm1e, _, _⟩ := hlqp_mte.ok (fun _ => False) s1c2 s1c2 s1e s1e mte mte (lowEq_refl _) omte omte
    have hmte_false : mte = false := by
      obtain ⟨mb, u, omb, op'⟩ := bind_ok_elim omte
      obtain ⟨rfl, rfl⟩ := haveMTE2Ext_false (by rw [hr1d]; exact noMte) omb
      obtain ⟨rfl, _⟩ := pure_ok_elim op'; rfl
    subst hmte_false
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    obtain ⟨acc', s1f, oacc', h1⟩ := bind_ok_elim h1
    obtain ⟨ha', hs1f⟩ := pure_ok_elim oacc'; subst acc'; subst s1f
    obtain ⟨ua, s1f2, oua, h1⟩ := bind_ok_elim h1
    let szA : Int := ↑(Int.toNatChecked (Int.ediv (Sail.BitVec.length op) 8))
    have hu_lqp : LowEqPureAction (if !IsAligned__1 va szA then AArch64_UnalignedAccessFaults acc va szA else pure false) :=
      lqp_ite _ (fun _ => LQPLeaf.ArmFull.Functions.AArch64_UnalignedAccessFaults acc va szA) (fun _ => lqp_pure false)
    obtain ⟨_, he1f2, _, hr1f2, _, hm1f2, _, _⟩ := hu_lqp.ok (fun _ => False) s1e s1e s1f2 s1f2 ua ua (lowEq_refl _) oua oua
    cases ua with
    | true =>
      simp only [↓reduceIte] at h1
      obtain ⟨_, _, hab1, _⟩ := bind_ok_elim h1
      obtain ⟨f, u, _, hab2⟩ := bind_ok_elim hab1
      exact (abort_noOk va f u () _ hab2).elim
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      obtain ⟨ad, s1g, otr, h1⟩ := bind_ok_elim h1
      have hr1_e : s1f2.regs = s.regs := hr1f2.trans (hr1e.trans hr1d)
      have hm1_e : s1f2.mem = s.mem := hm1f2.trans (hm1e.trans hm1d)
      have he1_e : s1f2.events = s.events := he1f2.trans (he1e.trans he1d)
      have haux_g := translateAddress_preservesReleaseCtrl va acc (IsAligned__1 va szA) _ otr
      have hvad : ad.vaddress = va := translateAddress_vaddress va acc (IsAligned__1 va szA) _ s1f2 s1g ad otr
      have hnf : IsFault ad = false := by
        cases hf : IsFault ad with
        | false => rfl
        | true =>
          rw [hf] at h1; simp only [↓reduceIte] at h1
          obtain ⟨_, _, hab, _⟩ := bind_ok_elim h1
          exact (abort_noOk _ _ _ _ _ hab).elim
      rw [hnf] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      obtain ⟨mte2, s1j, omte2, h1⟩ := bind_ok_elim h1
      have hmte2 : mte2 = false ∧ s1j = s1g := by
        obtain ⟨mb, u, omb, op'⟩ := bind_ok_elim omte2
        obtain ⟨rfl, rfl⟩ := haveMTE2Ext_false (by rw [featureAt_congr haux_g.1, featureAt_congr (congrArg Regs.FeatureImpl hr1_e)]; exact noMte) omb
        obtain ⟨b2, u2, ob2, op2⟩ := bind_ok_elim op'
        obtain ⟨rfl, rfl⟩ := pure_ok_elim ob2
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at op2
        obtain ⟨rfl, rfl⟩ := pure_ok_elim op2; exact ⟨rfl, rfl⟩
      obtain ⟨rfl, hs1j⟩ := hmte2; subst s1j
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      obtain ⟨hp_tr, hdv_tr, hmm⟩ := walk s1f2 s1g ad hr1_e hm1_e otr hnf
      obtain ⟨hG0, hU0⟩ := Mem.Store.Atomic.dataPage hmm
      obtain ⟨ms0, s1l, oms0, h1⟩ := bind_ok_elim h1
      obtain ⟨_, he_ms0, _, _, _, _, _, _⟩ :=
        (lqp_bind (lqp_occLabel 1656) fun l => lqp_undefined_PhysMemRetStatus l).ok (fun _ => False) s1g s1g s1l s1l ms0 ms0 (lowEq_refl _) oms0 oms0
      obtain ⟨_, s1m, oas, h1⟩ := bind_ok_elim h1
      obtain ⟨_, hs1m⟩ := assert_ok_elim _ _ oas; subst s1m
      obtain ⟨pr1, s1n, opm1, h1⟩ := bind_ok_elim h1
      simp only [Functor.map, EStateM.map] at opm1
      cases op1 : PhysMemRead ad _ acc none s1l with
      | error _ _ => rw [op1] at opm1; cases opm1
      | ok rv1 u1 =>
        rw [op1] at opm1; cases opm1
        obtain ⟨hret1, hp_pm1, hdv_pm1⟩ := Sve.physMemRead_nonGic_head_va ad _ acc none hrelAcc hG0 hU0 s1l s1n rv1.1 rv1.2 op1
        have hr_ms0 : s1l.regs = s1g.regs :=
          ((lqp_bind (lqp_occLabel 1656) fun l => lqp_undefined_PhysMemRetStatus l).ok (fun _ => False) s1g s1g s1l s1l ms0 ms0 (lowEq_refl _) oms0 oms0).2.2.2.1
        have hr_rd : s1n.regs = s1l.regs := physMemRead_nonGic_preserves_regs ad _ acc none hG0 op1
        have h_ep_rest : EventsPrefix s1n t ∧ dataVATraceV3 (eventDelta s1n t) =
            (if atomicCmpFail acc.modop cmp v then [] else [(some va.toNat, Sail.Int.toNatChecked (Int.ediv (Sail.BitVec.length op) 8), true)]) := by
          dsimp only at h1
          rw [hret1, isFault2_none] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
          obtain ⟨be, s1p, obe, h1⟩ := bind_ok_elim h1
          obtain ⟨_, he_be, _, hr_be, _, _, _, _⟩ :=
            (LQPLeaf.ArmFull.Functions.BigEndian acc.acctype).ok (fun _ => False) s1n s1n s1p s1p be be (lowEq_refl _) obe obe
          obtain ⟨mso, s1q, omso, h1⟩ := bind_ok_elim h1
          have hmso : mso = false ∧ s1q = s1p := by
            obtain ⟨b, u, ob, op'⟩ := bind_ok_elim omso
            obtain ⟨rfl, rfl⟩ := haveMTEStoreOnlyExt_false
              (by rw [featureAt_congr (congrArg Regs.FeatureImpl hr_be), featureAt_congr (congrArg Regs.FeatureImpl hr_rd),
                      featureAt_congr (congrArg Regs.FeatureImpl hr_ms0), featureAt_congr haux_g.1,
                      featureAt_congr (congrArg Regs.FeatureImpl hr1_e)]; exact noStoreOnly) ob
            simp only [Bool.false_eq_true, ↓reduceIte] at op'
            obtain ⟨rfl, rfl⟩ := pure_ok_elim op'; exact ⟨rfl, rfl⟩
          obtain ⟨hmso_f, hs1q⟩ := hmso; subst s1q; subst hmso_f
          simp only [Bool.false_eq_true, ↓reduceIte] at h1
          obtain ⟨acc'', s1r, oac, h1⟩ := bind_ok_elim h1
          obtain ⟨hacc'', hs1r⟩ := pure_ok_elim oac; subst acc''; subst s1r
          obtain ⟨s1s, ow, h1⟩ := jp_ite_unit_ok_elim h1
          have hwrite_info := ite_write_exact3 _ _ s1p s1s [(some va.toNat, Sail.Int.toNatChecked (Int.ediv (Sail.BitVec.length op) 8), true)] ow fun _ ow => by
            obtain ⟨be2, u1w, obe2, ow⟩ := bind_ok_elim ow
            obtain ⟨_, he_be2, _, hr_be2, _, _, _, _⟩ :=
              (LQPLeaf.ArmFull.Functions.BigEndian acc.acctype).ok (fun _ => False) s1p s1p u1w u1w be2 be2 (lowEq_refl _) obe2 obe2
            obtain ⟨ret2, u1w', opw, ow⟩ := bind_ok_elim ow
            have hG' : ∀ n : Nat, ((n == 4) &&
                (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address
                  (Sail.Int.toNatChecked (((Sail.BitVec.length ad.paddress.address) -i 1))) 16) ==
                Sail.BitVec.castWidth (m := 40) (ZeroExtend1
                  (m := (Sail.Int.toNatChecked ((((56 -i 1) -i 16) +i 1)))) GIC_BASE))) = false := fun n => by
              change ((n == 4) && (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
                Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE))) = false
              rw [hG0, Bool.and_false]
            have hU' : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address
                (Sail.Int.toNatChecked (((Sail.BitVec.length ad.paddress.address) -i 1))) 16) ==
                Sail.BitVec.castWidth (m := 40) (ZeroExtend1
                  (m := (Sail.Int.toNatChecked ((((56 -i 1) -i 16) +i 1)))) UART_BASE)) = false := by
              change (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
                Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false
              exact hU0
            unfold PhysMemWrite at opw; dsimp +zeta only at opw
            rw [hG', hU'] at opw; simp only [Bool.false_eq_true, ↓reduceIte] at opw
            obtain ⟨w1, _, osw1, op1w⟩ := bind_ok_elim opw
            obtain ⟨rfl, rfl⟩ := pure_ok_elim op1w
            change (PreSail.sail_mem_write _ : SailM _) u1w = .ok w1 _ at osw1
            rw [Mem.Store.sailMemWrite_run _ _ rfl u1w] at osw1
            cases osw1
            rw [isFault2_none] at ow; simp only [Bool.false_eq_true, ↓reduceIte] at ow
            obtain ⟨_, rfl⟩ := pure_ok_elim ow
            refine ⟨EventsPrefix.of_append (by simp [he_be2]; rfl), hr_be2, ?_⟩
            rw [eventDelta_of_append (by simp [he_be2]; rfl), write_exact3 hrelAcc, hvad]
          obtain ⟨sp, u, osp, h1⟩ := bind_ok_elim h1
          obtain ⟨rfl, rfl⟩ := readReg_speInFlight_false
            (by rw [hwrite_info.2.1, hr_be, hr_rd, hr_ms0, haux_g.2, hr1_e]; exact noSpe) osp
          simp only [Bind.bind, EStateM.bind, Pure.pure] at h1
          rw [osp] at h1
          simp only [Bool.false_eq_true, ↓reduceIte] at h1
          injection h1 with hv ht
          have hts : t = u := ht.symm
          subst hts
          subst hv
          refine ⟨(EventsPrefix.of_eq he_be).trans hwrite_info.1, ?_⟩
          rw [show eventDelta s1n t = eventDelta s1p t by simp [eventDelta, he_be], hwrite_info.2.2]
          cases acc.modop <;> simp [atomicCmpFail, Sail.BitVec.castWidth_eq]
        have h_ep_sl : EventsPrefix s s1l := ((EventsPrefix.of_eq he1_e).trans hp_tr).trans (EventsPrefix.of_eq he_ms0)
        have hdv_sl : dataVATraceV3 (eventDelta s s1l) = [] := by
          have : eventDelta s s1l = eventDelta s1f2 s1g := by simp [eventDelta, he1_e, he_ms0]
          rw [this]; exact hdv_tr
        obtain ⟨h_ep_rest, hwr⟩ := h_ep_rest
        refine ⟨h_ep_sl.trans (hp_pm1.trans h_ep_rest), ?_⟩
        rw [eventDelta_concat h_ep_sl (hp_pm1.trans h_ep_rest), dataVATraceV3_append, hdv_sl, List.nil_append,
            eventDelta_concat hp_pm1 h_ep_rest, dataVATraceV3_append, hdv_pm1, hvad, hwr]
        rfl
  · exact absurd trivial htriv

end

end IsaWitness.Std.Leak

