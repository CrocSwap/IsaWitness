/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CallEventsV1Mem
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CallEventsV1Lift
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CallEventsV1Mem
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleDataMemHeadVA
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleMemCallDischarge

/-!
# `CallEventsV1`: atomics and the result-aware lift (decisions 231 M1, 233)

A successful release `MemAtomic` logs one explicit read of the operand width at `va`, then one
    explicit write there
unless a compare op fails (`memAtomic_trace`). Whether it writes depends on the value the call
    returns, so the access
function of the lift here sees the call's result (`AccFnR`, `accLogR`, `prog_callBytesOkR`)
`memCallV1R_bytes`
covers the memory calls of `MemV1` plus the atomics.
-/

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-! ## Atomics -/

@[expose] public section

/-- `MemAtomic`'s comparison failure: only a compare op (CAS, GCSSS1) whose returned old value
    differs from the
comparand fails, and then the atomic does not write. -/
def atomicCmpFail {k : Nat} (modop : MemAtomicOp) (cmp old : BitVec k) : Bool :=
  match modop with
  | .MemAtomicOp_CAS => cmp != old
  | .MemAtomicOp_GCSSS1 => cmp != old
  | _ => false

end

private theorem write_exact {acc : AccessDescriptor} (h : isReleaseAccType acc)
    {ti : Option TranslationInfo} {n : Nat} {va : BitVec 64} {pa : BitVec 56} {v : BitVec (8 * n)} :
    dataVATraceV2 [.memWrite (write_request acc ti n va pa v).pa.toNat n
      ((write_request acc ti n va pa v).va.map (·.toNat))
      (write_request acc ti n va pa v).access_kind
      (write_request acc ti n va pa v).value
      (write_request acc ti n va pa v).tag] = [(some va.toNat, n, true)] := by
  rcases h with h | h <;>
    simp [write_request, AccessDescriptor_to_Access_kind, h, dataVATraceV2, isExplicitV2]

private theorem ite_write_exact (cond : Bool) (m : SailM Unit) (s t : State)
    (L : List (Option Nat × Nat × Bool))
    (h : (if cond then m else pure ()) s = .ok () t)
    (hm : cond = true → m s = .ok () t → EventsPrefix s t ∧ t.regs = s.regs ∧ dataVATraceV2
     (eventDelta s t) = L) :
    EventsPrefix s t ∧ t.regs = s.regs ∧ dataVATraceV2 (eventDelta s t) = (if cond then L else [])
        :=
      by
  cases cond with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨_, rfl⟩ := pure_ok_elim h
    exact ⟨EventsPrefix.refl _, rfl, by simp [eventDelta, dataVATraceV2_nil]⟩
  | true =>
    simp only [↓reduceIte] at h ⊢
    exact hm rfl h

@[expose] public section

/-- **Atomic, exact trace.** A successful release `MemAtomic` logs one explicit read at `va` of the
    operand width,
then possibly one explicit write there. -/
theorem memAtomic_trace {k : Nat} (va : BitVec 64) (cmp op : BitVec k) (acc : AccessDescriptor)
    (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc)
    (s t : State) (v : BitVec k)
    (hrel : DataMemRelease s)
    (h1 : MemAtomic va cmp op acc s = .ok v t) :
    EventsPrefix s t ∧ dataVATraceV2 (eventDelta s t) =
      (some va.toNat, Sail.Int.toNatChecked (Int.ediv (Sail.BitVec.length op) 8), false) ::
        (if atomicCmpFail acc.modop cmp v then [] else
         [(some va.toNat, Sail.Int.toNatChecked (Int.ediv (Sail.BitVec.length op) 8), true)]) :=
          by
  have h_ep_full : EventsPrefix s t :=
    (memAtomic_pair va cmp op cmp op acc hel hrelAcc (fun _ => False) s s t t v v hrel
     (lowEq_refl s) h1 h1 (fun _ _ => id) rfl).1
  unfold MemAtomic at h1
  obtain ⟨_, s1a, oa1, h1⟩ := bind_ok_elim h1
  obtain ⟨_, hs1a⟩ := assert_ok_elim _ _ oa1; subst s1a
  obtain ⟨_, s1b, oa2, h1⟩ := bind_ok_elim h1
  obtain ⟨_, hs1b⟩ := assert_ok_elim _ _ oa2; subst s1b
  obtain ⟨_, s1c, ou1, h1⟩ := bind_ok_elim h1
  have hlqp_ov : LowEqPureAction
      (do (Sail.BitVec.castWidth) <$>
       (undefined_bitvector_at (← occLabel 1654) (Sail.Int.toNatChecked (Sail.BitVec.length op))) :
           SailM (BitVec k)) :=
    lqp_bind (lqp_occLabel 1654) fun l => lqp_map _ (lqp_choose_bv l _)
  obtain ⟨_, he1c1, _, hr1c1, _, hm1c1, _, _⟩ :=
    hlqp_ov.ok (fun _ => False) s s s1c s1c _ _ (lowEq_refl _) ou1 ou1
  obtain ⟨_, s1c2, ou2, h1⟩ := bind_ok_elim h1
  have hlqp_nv : LowEqPureAction
      (do (Sail.BitVec.castWidth) <$>
       (undefined_bitvector_at (← occLabel 1655) (Sail.Int.toNatChecked (Sail.BitVec.length op))) :
           SailM (BitVec k)) :=
    lqp_bind (lqp_occLabel 1655) fun l => lqp_map _ (lqp_choose_bv l _)
  obtain ⟨_, he1c2, _, hr1c2, _, hm1c2, _, _⟩ :=
    hlqp_nv.ok (fun _ => False) s1c s1c s1c2 s1c2 _ _ (lowEq_refl _) ou2 ou2
  have he1d : s1c2.events = s.events := he1c2.trans he1c1
  have hr1d : s1c2.regs = s.regs := hr1c2.trans hr1c1
  have hm1d : s1c2.mem = s.mem := hm1c2.trans hm1c1
  by_cases htriv : True
  · obtain ⟨mte, s1e, omte, h1⟩ := bind_ok_elim h1
    have hlqp_mte : LowEqPureAction (do pure ((← HaveMTE2Ext ()) && acc.tagchecked)) :=
      lqp_bind (LQPLeaf.ArmFull.Functions.HaveMTE2Ext ()) fun b => lqp_pure (b && acc.tagchecked)
    obtain ⟨_, he1e, _, hr1e, _, hm1e, _, _⟩ :=
      hlqp_mte.ok (fun _ => False) s1c2 s1c2 s1e s1e mte mte (lowEq_refl _) omte omte
    have hmte_false : mte = false := by
      obtain ⟨mb, u, omb, op'⟩ := bind_ok_elim omte
      obtain ⟨rfl, rfl⟩ := haveMTE2Ext_false (by rw [hr1d]; exact hrel.ctrl.mte2Off) omb
      obtain ⟨rfl, _⟩ := pure_ok_elim op'; rfl
    subst hmte_false
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    obtain ⟨acc', s1f, oacc', h1⟩ := bind_ok_elim h1
    obtain ⟨ha', hs1f⟩ := pure_ok_elim oacc'; subst acc'; subst s1f
    obtain ⟨ua, s1f2, oua, h1⟩ := bind_ok_elim h1
    let szA : Int := ↑(Int.toNatChecked (Int.ediv (Sail.BitVec.length op) 8))
    have hu_lqp : LowEqPureAction
        (if !IsAligned__1 va szA then AArch64_UnalignedAccessFaults acc va szA else pure false) :=
      lqp_ite _ (fun _ => LQPLeaf.ArmFull.Functions.AArch64_UnalignedAccessFaults acc va szA) (fun _ => lqp_pure false)
    obtain ⟨_, he1f2, _, hr1f2, _, hm1f2, _, _⟩ :=
      hu_lqp.ok (fun _ => False) s1e s1e s1f2 s1f2 ua ua (lowEq_refl _) oua oua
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
      have hts_e : TScope s1f2 := tscope_of_regs_eq (dataMemRelease_tscope hrel) hr1_e
      have haux_g := translateAddress_preservesReleaseCtrl va acc (IsAligned__1 va szA) _ otr
      have hvad : ad.vaddress = va :=
        translateAddress_vaddress va acc (IsAligned__1 va szA) _ s1f2 s1g ad otr
      have ⟨hp_tr, hng_tr⟩ := translateAddress_nonGicNonExplicit va acc (IsAligned__1 va szA) _
        hel s1f2 s1g ad hts_e.1.1 hts_e.1.2 hts_e.2.1 hts_e.2.2.1 hts_e.2.2.2 otr
      have hdv_tr : dataVATraceV2 (eventDelta s1f2 s1g) = [] :=
        (nonGicNonExplicit_to_dataVATraceV2_nil hng_tr
          (hrel.ctrl.noGicWalk s1f2 va acc (IsAligned__1 va szA) _ ad s1g hm1_e hel otr)).2.2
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
        obtain ⟨rfl, rfl⟩ := haveMTE2Ext_false (by rw [featureAt_congr haux_g.1,
                                                       featureAt_congr
                                                         (congrArg Regs.FeatureImpl hr1_e)]; exact
                                                         hrel.ctrl.mte2Off) omb
        obtain ⟨b2, u2, ob2, op2⟩ := bind_ok_elim op'
        obtain ⟨rfl, rfl⟩ := pure_ok_elim ob2
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at op2
        obtain ⟨rfl, rfl⟩ := pure_ok_elim op2; exact ⟨rfl, rfl⟩
      obtain ⟨rfl, hs1j⟩ := hmte2; subst s1j
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      have hG0 :
          (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
          Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false := by
        simpa [bv_addInt_zero] using hrel.ctrl.noGicTrans s1f2 va acc (IsAligned__1 va szA) _ ad s1g hm1_e hel otr 0 (by omega) (by omega)
      have hU0 :
          (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
          Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false := by
        simpa [bv_addInt_zero] using hrel.ctrl.noUartTrans s1f2 va acc (IsAligned__1 va szA) _ ad s1g hm1_e hel otr 0 (by omega) (by omega)
      obtain ⟨ms0, s1l, oms0, h1⟩ := bind_ok_elim h1
      obtain ⟨_, he_ms0, _, _, _, _, _, _⟩ :=
        (lqp_bind (lqp_occLabel 1656) fun l => lqp_undefined_PhysMemRetStatus l).ok
            (fun _ => False) s1g s1g s1l s1l ms0 ms0 (lowEq_refl _) oms0 oms0
      obtain ⟨_, s1m, oas, h1⟩ := bind_ok_elim h1
      obtain ⟨_, hs1m⟩ := assert_ok_elim _ _ oas; subst s1m
      obtain ⟨pr1, s1n, opm1, h1⟩ := bind_ok_elim h1
      simp only [Functor.map, EStateM.map] at opm1
      cases op1 : PhysMemRead ad _ acc none s1l with
      | error _ _ => rw [op1] at opm1; cases opm1
      | ok rv1 u1 =>
        rw [op1] at opm1; cases opm1
        obtain ⟨hret1, hp_pm1, hdv_pm1⟩ :=
          physMemRead_nonGic_head_va ad _ acc none hrelAcc hG0 hU0 s1l s1n rv1.1 rv1.2 op1
        have hr_ms0 : s1l.regs = s1g.regs :=
          ((lqp_bind (lqp_occLabel 1656) fun l => lqp_undefined_PhysMemRetStatus l).ok
           (fun _ => False) s1g s1g s1l s1l ms0 ms0 (lowEq_refl _) oms0 oms0).2.2.2.1
        have hr_rd : s1n.regs = s1l.regs := physMemRead_nonGic_preserves_regs ad _ acc none hG0 op1
        have h_ep_rest : EventsPrefix s1n t ∧ dataVATraceV2 (eventDelta s1n t) =
            (if atomicCmpFail acc.modop cmp v then [] else
             [(some va.toNat, Sail.Int.toNatChecked (Int.ediv (Sail.BitVec.length op) 8), true)]) :=
              by
          dsimp only at h1
          rw [hret1, isFault2_none] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
          obtain ⟨be, s1p, obe, h1⟩ := bind_ok_elim h1
          obtain ⟨_, he_be, _, hr_be, _, _, _, _⟩ :=
            (LQPLeaf.ArmFull.Functions.BigEndian acc.acctype).ok
                (fun _ => False) s1n s1n s1p s1p be be (lowEq_refl _) obe obe
          obtain ⟨mso, s1q, omso, h1⟩ := bind_ok_elim h1
          have hmso : mso = false ∧ s1q = s1p := by
            obtain ⟨b, u, ob, op'⟩ := bind_ok_elim omso
            obtain ⟨rfl, rfl⟩ := haveMTEStoreOnlyExt_false
              (by rw [featureAt_congr (congrArg Regs.FeatureImpl hr_be),
                      featureAt_congr (congrArg Regs.FeatureImpl hr_rd),
                      featureAt_congr (congrArg Regs.FeatureImpl hr_ms0), featureAt_congr haux_g.1,
                      featureAt_congr (congrArg Regs.FeatureImpl hr1_e)]; exact
                      hrel.ctrl.mteStoreOnlyOff) ob
            simp only [Bool.false_eq_true, ↓reduceIte] at op'
            obtain ⟨rfl, rfl⟩ := pure_ok_elim op'; exact ⟨rfl, rfl⟩
          obtain ⟨hmso_f, hs1q⟩ := hmso; subst s1q; subst hmso_f
          simp only [Bool.false_eq_true, ↓reduceIte] at h1
          obtain ⟨acc'', s1r, oac, h1⟩ := bind_ok_elim h1
          obtain ⟨hacc'', hs1r⟩ := pure_ok_elim oac; subst acc''; subst s1r
          obtain ⟨s1s, ow, h1⟩ := jp_ite_unit_ok_elim h1
          have hwrite_info := ite_write_exact _ _ s1p s1s
              [(some va.toNat, Sail.Int.toNatChecked (Int.ediv (Sail.BitVec.length op) 8), true)] ow fun _ ow => by
            obtain ⟨be2, u1w, obe2, ow⟩ := bind_ok_elim ow
            obtain ⟨_, he_be2, _, hr_be2, _, _, _, _⟩ :=
              (LQPLeaf.ArmFull.Functions.BigEndian acc.acctype).ok
                  (fun _ => False) s1p s1p u1w u1w be2 be2 (lowEq_refl _) obe2 obe2
            obtain ⟨ret2, u1w', opw, ow⟩ := bind_ok_elim ow
            have hG' : ∀ n : Nat, ((n == 4) &&
                (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address
                  (Sail.Int.toNatChecked (((Sail.BitVec.length ad.paddress.address) -i 1))) 16) ==
                Sail.BitVec.castWidth (m := 40) (ZeroExtend1
                  (m := (Sail.Int.toNatChecked ((((56 -i 1) -i 16) +i 1)))) GIC_BASE))) = false :=
                  fun n => by
              change ((n == 4) && (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
                Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE))) = false
              rw [hG0, Bool.and_false]
            have hU' : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address
                (Sail.Int.toNatChecked (((Sail.BitVec.length ad.paddress.address) -i 1))) 16) ==
                Sail.BitVec.castWidth (m := 40) (ZeroExtend1
                  (m := (Sail.Int.toNatChecked ((((56 -i 1) -i 16) +i 1))))
                      UART_BASE)) = false := by
              change (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address
                                                       55 16) ==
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
            rw [eventDelta_of_append (by simp [he_be2]; rfl), write_exact hrelAcc, hvad]
          obtain ⟨sp, u, osp, h1⟩ := bind_ok_elim h1
          obtain ⟨rfl, rfl⟩ := readReg_speInFlight_false
            (by rw [hwrite_info.2.1, hr_be, hr_rd, hr_ms0, haux_g.2,
                    hr1_e]; exact hrel.ctrl.speNotInFlight) osp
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
        have h_ep_sl : EventsPrefix s s1l :=
          ((EventsPrefix.of_eq he1_e).trans hp_tr).trans (EventsPrefix.of_eq he_ms0)
        have hdv_sl : dataVATraceV2 (eventDelta s s1l) = [] := by
          have : eventDelta s s1l = eventDelta s1f2 s1g := by simp [eventDelta, he1_e, he_ms0]
          rw [this]; exact hdv_tr
        obtain ⟨h_ep_rest, hwr⟩ := h_ep_rest
        refine ⟨h_ep_full, ?_⟩
        rw [eventDelta_concat h_ep_sl (hp_pm1.trans h_ep_rest), dataVATraceV2_append, hdv_sl,
            List.nil_append,
            eventDelta_concat hp_pm1 h_ep_rest, dataVATraceV2_append, hdv_pm1, hvad, hwr]
        rfl
  · exact absurd trivial htriv

end

private theorem tb_cons (x : Option Nat × Nat × Bool) (l : List (Option Nat × Nat × Bool)) :
    traceBytes (x :: l) = traceBytes [x] ++ traceBytes l := by
  simp [traceBytes]

private theorem ab_cons (x : Bool × BitVec 64 × Nat) (l : List (Bool × BitVec 64 × Nat)) :
    accBytes (x :: l) = accBytes [x] ++ accBytes l := by
  simp [accBytes]

private theorem tb_ab (va : BitVec 64) (n : Nat) (w : Bool) :
    traceBytes [(some va.toNat, n, w)] = accBytes [(w, va, n)] := by
  simp [traceBytes, accBytes, toNat_add_ofNat]

private theorem atomic_width {k : Nat} (op : BitVec k) :
    Sail.Int.toNatChecked (Int.ediv (Sail.BitVec.length op) 8) = k / 8 := by
  show Sail.Int.toNatChecked ((k : Int) / 8) = k / 8
  rw [Sail.Int.toNatChecked_of_nonneg _ (by omega)]
  omega

/-! ## The result-aware lift -/

@[expose] public section

/-- The accesses of one call, from the registers when it is made and the value it returns. -/
abbrev AccFnR := ∀ {α : Type}, Regs → Call α → α → List (Bool × BitVec 64 × Nat)

/-- The accesses of the calls a run of `p` under `H` makes, in order; a call contributes once it has
    returned. -/
noncomputable def accLogR (H : Handler) (A : AccFnR) : Prog → State → List (Bool × BitVec 64 × Nat)
  | .done, _ => []
  | .setRegs g _ _ k, s => accLogR H A k { s with regs := g s s.regs }
  | .bump site k, s => accLogR H A k (bumpState site s)
  | .skip ks k, s => accLogR H A k (skipState (ks s.regs) s)
  | .peek f k, s => accLogR H A (k (f s.regs)) s
  | .choose site u k, s =>
    match u.run (nextLabel site s) (bumpState site s) with
    | .ok v s' => accLogR H A (k v) s'
    | .error _ _ => []
  | .test c t e, s => if c s then accLogR H A t s else accLogR H A e s
  | .call c k, s =>
    match H (c s) s with
      | .ok v s' => A s.regs (c s) v ++ accLogR H A (k v) s'
      | .error _ _ => []
  | .raise _, _ => []

/-- One call's events against its accesses at the value it returns, ok path only. -/
def CallBytesOkR (A : AccFnR) {α : Type} (c : Call α) (s : State) : Prop :=
  ∀ v t, c.run s = .ok v t → EventsPrefix s t ∧ ∀ b, b ∈ runBytes s t ↔ b ∈ accBytes (A s.regs c v)

/-- `CallBytesOkR` at every call the real run of `p` from `s` reaches, and every reached draw is
    safe. -/
noncomputable def CallsBytesOkR (A : AccFnR) : Prog → State → Prop
  | .done, _ => True
  | .setRegs g _ _ k, s => CallsBytesOkR A k { s with regs := g s s.regs }
  | .bump site k, s => CallsBytesOkR A k (bumpState site s)
  | .skip ks k, s => CallsBytesOkR A k (skipState (ks s.regs) s)
  | .peek f k, s => CallsBytesOkR A (k (f s.regs)) s
  | .choose site u k, s =>
    u.Safe ∧ match u.run (nextLabel site s) (bumpState site s) with
      | .ok v s' => CallsBytesOkR A (k v) s'
      | .error _ _ => True
  | .test c t e, s => if c s then CallsBytesOkR A t s else CallsBytesOkR A e s
  | .call c k, s =>
    CallBytesOkR A (c s) s ∧ match (c s).run s with
      | .ok v s' => CallsBytesOkR A (k v) s'
      | .error _ _ => True
  | .raise _, _ => True

/-- The accesses of a memory call at its result: `memAccs`, and for an atomic a read of the operand
    width, then a
write unless its compare fails. -/
def memAccsR : {α : Type} → Mem.Call α → α → List (Bool × BitVec 64 × Nat)
  | _, @Mem.Call.atomic k va cmp _ acc, v =>
    (false, va, k / 8) :: (if atomicCmpFail acc.modop cmp v then [] else [(true, va, k / 8)])
  | _, c, _ => memAccs c

/-- `MemV1` plus the atomics of an EL0 GPR/AdvSIMD access. -/
def MemV1R : {α : Type} → Mem.Call α → Prop
  | _, .atomic _ _ _ acc => acc.el = EL0 ∧ isReleaseAccType acc
  | _, c => MemV1 c

end

@[expose] public section

/-- **The result-aware ok-path lift (CallEventsV1).** If every call a successful real run reaches
    meets
`CallBytesOkR`, the run's explicit data bytes are exactly the bytes of its result-aware call log. -/
theorem prog_callBytesOkR (A : AccFnR) (p : Prog) (s : State) (h : CallsBytesOkR A p s) (t : State)
    (hrun : Prog.runWith (fun c => c.run) p s = .ok () t) :
    EventsPrefix s t ∧ ∀ b, b ∈ runBytes s t ↔ b ∈ accBytes (accLogR (fun c => c.run) A p s) := by
  induction p generalizing s with
  | done =>
    simp only [Prog.runWith, EStateM.Result.ok.injEq, true_and] at hrun
    subst hrun
    exact ⟨EventsPrefix.refl s, by simp [runBytes_self, accLogR, accBytes]⟩
  | setRegs g fp frames k ih =>
    simp only [Prog.runWith, accLogR] at hrun ⊢
    exact tr_ok (s' := { s with regs := g s s.regs }) rfl (ih _ h hrun)
  | bump site k ih =>
    simp only [Prog.runWith, accLogR] at hrun ⊢
    exact tr_ok (bump_events site s) (ih _ h hrun)
  | skip ks k ih =>
    simp only [Prog.runWith, accLogR] at hrun ⊢
    exact tr_ok (skip_events _ s) (ih _ h hrun)
  | peek f k ih =>
    simp only [Prog.runWith, accLogR] at hrun ⊢
    exact ih (f s.regs) s h hrun
  | choose site u k ih =>
    simp only [CallsBytesOkR] at h
    obtain ⟨hu, hk⟩ := h
    obtain ⟨v, hv⟩ := undef_pure u hu (nextLabel site s) (bumpState site s)
    simp only [hv] at hk
    simp only [Prog.runWith, accLogR, hv] at hrun ⊢
    exact tr_ok (bump_events site s) (ih v _ hk hrun)
  | test c t' e' iht ihe =>
    simp only [CallsBytesOkR] at h
    simp only [Prog.runWith, accLogR] at hrun ⊢
    cases hc : c s
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h hrun ⊢
      exact ihe s h hrun
    · simp only [hc, ↓reduceIte] at h hrun ⊢
      exact iht s h hrun
  | call c k ih =>
    simp only [CallsBytesOkR] at h
    obtain ⟨hok, hk⟩ := h
    simp only [Prog.runWith, accLogR] at hrun ⊢
    cases o : (c s).run s with
    | error e u => rw [o] at hrun; cases hrun
    | ok v u =>
      rw [o] at hrun hk
      simp only [o]
      obtain ⟨pu, bu⟩ := hok v u o
      obtain ⟨pt, bt⟩ := ih v u hk hrun
      refine ⟨prefix_trans pu pt, fun b => ?_⟩
      rw [runBytes_append pu pt, accBytes_append, List.mem_append, List.mem_append, bu b, bt b]
  | raise e => simp [Prog.runWith] at hrun

/-- **One memory call at its result, ok path (CallEventsV1).** A call of `MemV1R` run successfully
    from a state in
the Normal-WB data scope appends events whose explicit bytes are exactly the bytes of `memAccsR` at
    the returned
value.

**Vacuous: `RelWB` is unsatisfiable (decision 278); see `Rel2.memCallV1R_bytes`.** -/
theorem memCallV1R_bytes {α : Type} (c : Mem.Call α) (hc : MemV1R c) (s : State) (hrel : RelWB s)
    (v : α) (t : State)
    (h : c.run s = .ok v t) :
    EventsPrefix s t ∧ ∀ b, b ∈ runBytes s t ↔ b ∈ accBytes (memAccsR c v) := by
  cases c
  case atomic k va cmp op acc =>
    obtain ⟨hel, hra⟩ := hc
    obtain ⟨hp, hd⟩ := memAtomic_trace va cmp op acc hel hra s t v hrel.1 h
    refine ⟨hp, fun b => ?_⟩
    rw [runBytes, hd, atomic_width]
    simp only [memAccsR]
    cases atomicCmpFail acc.modop cmp v
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [tb_cons, ab_cons (false, va, _), tb_ab, tb_ab]
    · simp only [↓reduceIte]
      rw [tb_ab]
  all_goals
    simp only [MemV1R] at hc
    simp only [memAccsR]
    exact memCallV1_bytes _ hc s hrel v t h

end

end IsaWitness.Std.Leak
