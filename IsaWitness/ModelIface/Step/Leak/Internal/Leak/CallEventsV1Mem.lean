/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CallEventsV1Read
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CallEventsV1Lift
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleDataMemHeadVA
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleMemCallDischarge
public import IsaWitness.ModelIface.Step.Shims

/-!
# `CallEventsV1`: the bytes of a whole data read (ok path, decision 233)

`Mem_read__2` splits an access into single-copy accesses: whole, two halves
    (16-byte AdvSIMD, aligned pairs), or a
byte loop (unaligned). On Normal write-back memory each single-copy access logs exactly its own
    `(va, size)`
(`memSingle_read_trace_wb`), so the explicit bytes of the whole read are the bytes `va .. va + size
    - 1`
(`memRead2_bytes_wb`). Error paths are the named open item R10.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxHeartbeats 1500000

@[expose] public section

/-- The bytes `va + i`, `i < n`, with write flag `w`. -/
def VaRange (w : Bool) (va : BitVec 64) (n : Nat) (b : VByte) : Prop :=
  b.1 = w ∧ ∃ i, i < n ∧ b.2 = some (va + BitVec.ofNat 64 i).toNat

/-- The data-memory scope with Normal write-back memory at the state and at every single-copy
    successor.

**UNSATISFIABLE (decision 278): lane-a2 proved that no state satisfies `DataMemRelease`, so every
    statement assuming it, `RelWB` included, is vacuous. Use the repaired copy in namespace
        `IsaWitness.Std.Leak.Rel2` (module `Leak/Internal/Leak/CycleMemCallDischargeRel2`).** -/
def RelWB (s : State) : Prop := DataMemRelease s ∧ ∀ u, MemSingleReach s u → UserDataWB u

end

theorem RelWB.after {s u : State} (h : RelWB s) (hr : MemSingleReach s u) : RelWB u :=
  ⟨h.1.afterReach hr, fun w hw => h.2 w (hr.trans hw)⟩

/-! ## Byte arithmetic -/

private theorem toNat_add_ofNat (va : BitVec 64) (i : Nat) :
    (va + BitVec.ofNat 64 i).toNat = (va.toNat + i) % 2 ^ 64 := by
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]

theorem traceBytes_one (va : BitVec 64) (n : Nat) (w : Bool) (b : VByte) :
    b ∈ traceBytes [(some va.toNat, n, w)] ↔ VaRange w va n b := by
  obtain ⟨b1, b2⟩ := b
  simp only [traceBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map,
             List.mem_range,
    VaRange, toNat_add_ofNat, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, rfl, rfl⟩; exact ⟨rfl, i, hi, rfl⟩
  · rintro ⟨rfl, i, hi, rfl⟩; exact ⟨i, hi, rfl, rfl⟩

private theorem addInt_nat (va : BitVec 64) (h : Nat) : BitVec.addInt va (h : Int) = va +
    BitVec.ofNat 64 h :=
  by
  simp [BitVec.addInt]

private theorem vaRange_halves (w : Bool) (va : BitVec 64) (h : Nat) (b : VByte) :
    (VaRange w va h b ∨ VaRange w (BitVec.addInt va (h : Int)) h b) ↔ VaRange w va (h + h) b := by
  rw [addInt_nat]
  constructor
  · rintro (⟨hw, i, hi, hb⟩ | ⟨hw, i, hi, hb⟩)
    · exact ⟨hw, i, by omega, hb⟩
    · refine ⟨hw, h + i, by omega, ?_⟩
      rw [hb, BitVec.add_assoc, BitVec.ofNat_add]
  · rintro ⟨hw, i, hi, hb⟩
    by_cases hlt : i < h
    · exact .inl ⟨hw, i, hlt, hb⟩
    · refine .inr ⟨hw, i - h, by omega, ?_⟩
      rw [hb, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' (by omega)]

private theorem add_ofNat_zero (x : BitVec 64) : x + BitVec.ofNat 64 0 = x := by simp

private theorem vaRange_loop (w : Bool) (va : BitVec 64) (n : Nat) (hn : 1 ≤ n) (b : VByte) :
    (VaRange w va 1 b ∨ ∃ i : Int, 1 ≤ i ∧ i ≤ ((n - 1 : Nat) : Int) ∧ VaRange w
     (BitVec.addInt va i) 1 b) ↔
      VaRange w va n b := by
  constructor
  · rintro (⟨hw, i, hi, hb⟩ | ⟨i, h1, h2, hw, j, hj, hb⟩)
    · exact ⟨hw, i, by omega, hb⟩
    · refine ⟨hw, i.toNat, by omega, ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0
      obtain ⟨m, rfl⟩ : ∃ m : Nat, i = m := ⟨i.toNat, by omega⟩
      rw [hb]; simp [BitVec.addInt]
  · rintro ⟨hw, i, hi, hb⟩
    by_cases h0 : i = 0
    · subst h0; exact .inl ⟨hw, 0, by omega, hb⟩
    · refine .inr ⟨(i : Int), by omega, by omega, hw, 0, by omega, ?_⟩
      rw [hb, add_ofNat_zero, addInt_nat]


private theorem vaRange_loop0 (w : Bool) (base : BitVec 64) (n : Nat) (hn : 1 ≤ n) (b : VByte) :
    (∃ i : Int, ((0 : Nat) : Int) ≤ i ∧ i ≤ (n : Int) - 1 ∧ VaRange w (BitVec.addInt base i) 1 b) ↔
      VaRange w base n b := by
  constructor
  · rintro ⟨i, h1, h2, hw, j, hj, hb⟩
    have hj0 : j = 0 := by omega
    subst hj0
    obtain ⟨m, rfl⟩ : ∃ m : Nat, i = m := ⟨i.toNat, by omega⟩
    refine ⟨hw, m, by omega, ?_⟩
    rw [hb]; simp [BitVec.addInt]
  · rintro ⟨hw, i, hi, hb⟩
    refine ⟨(i : Int), by omega, by omega, hw, 0, by omega, ?_⟩
    rw [hb, add_ofNat_zero, addInt_nat]

/-! ## The `VBytes` combinators -/

private def VBytes {α : Type} (P : VByte → Prop) (m : SailM α) : Prop :=
  ∀ s v t, RelWB s → m s = .ok v t → MemSingleReach s t ∧ EventsPrefix s t ∧ ∀ b, b ∈ runBytes s t ↔
      P b

private theorem vb_congr {α : Type} {P Q : VByte → Prop} {m : SailM α} (h : ∀ b, P b ↔ Q b)
    (hm : VBytes P m) :
    VBytes Q m :=
  fun s v t hr hrun => let ⟨a, b, c⟩ := hm s v t hr hrun; ⟨a, b, fun x => (c x).trans (h x)⟩

private theorem vb_noOk {α : Type} (P : VByte → Prop) {m : SailM α}
    (hno : ∀ s a t, m s ≠ .ok a t) : VBytes P m :=
  fun s v t _ h => (hno s v t h).elim

private theorem vb_pure {α : Type} (a : α) : VBytes (fun _ => False) (Pure.pure a : SailM α) :=
  fun s _ t _ h => by
    obtain ⟨rfl, rfl⟩ := pure_ok_elim h
    exact ⟨.refl _, EventsPrefix.refl _, fun b => by simp [runBytes_self]⟩

private theorem vb_lqp {α : Type} {m : SailM α} (hm : LowEqPureAction m) : VBytes
    (fun _ => False) m :=
  fun s v t _ h => by
    obtain ⟨_, he, _, hr, _, hmem, _, _⟩ := hm.ok (fun _ => False) s s t t v v (lowEq_refl s) h h
    refine ⟨.step (.pure_rm hr hmem) (.refl _), EventsPrefix.of_eq he, fun b => ?_⟩
    rw [runBytes_congr_left t he.symm, runBytes_self]
    simp

private theorem vb_bind {α β : Type} {P Q : VByte → Prop} {x : SailM α} {k : α → SailM β}
    (hx : VBytes P x) (hk : ∀ a, VBytes Q (k a)) : VBytes (fun b => P b ∨ Q b) (x >>= k) :=
  fun s b t hrel h => by
    obtain ⟨a, u, ox, ok⟩ := bind_ok_elim h
    obtain ⟨hru, hpu, bu⟩ := hx s a u hrel ox
    obtain ⟨hrt, hpt, bt⟩ := hk a u b t (hrel.after hru) ok
    refine ⟨hru.trans hrt, hpu.trans hpt, fun y => ?_⟩
    rw [runBytes_append hpu hpt, List.mem_append, bu y, bt y]

private theorem vb_bind_lqp {α β : Type} {P : VByte → Prop} {x : SailM α} {k : α → SailM β}
    (hx : LowEqPureAction x) (hk : ∀ a, VBytes P (k a)) : VBytes P (x >>= k) :=
  vb_congr (fun _ => by simp) (vb_bind (vb_lqp hx) hk)

private theorem vb_map {α β : Type} {P : VByte → Prop} (f : α → β) {m : SailM α} (hm : VBytes P m) :
    VBytes P (f <$> m) :=
  fun s b t hrel h => by
    simp only [Functor.map, EStateM.map] at h
    cases om : m s with
    | error _ _ => rw [om] at h; cases h
    | ok a u => rw [om] at h; cases h; exact hm s a t hrel om

private theorem vb_ite {α : Type} {P : VByte → Prop} (c : Prop) [Decidable c] {t e : SailM α}
    (ht : c → VBytes P t) (he : ¬ c → VBytes P e) : VBytes P (if c then t else e) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ht hc
  · simp only [hc, ↓reduceIte]; exact he hc

private theorem vb_assert_bind {α : Type} {P : VByte → Prop} (c : Bool)
    (msg : String) {k : Unit → SailM α}
    (hk : c = true → VBytes P (k ())) : VBytes P (ArmFull.assert c msg >>= k) :=
  fun s v t hrel h => by
    obtain ⟨_, u, oa, ok⟩ := bind_ok_elim h
    obtain ⟨hc, rfl⟩ := assert_ok_elim _ _ oa
    exact hk hc _ v t hrel ok

private theorem vb_bind_const_false {α : Type} {P : VByte → Prop} {x : SailM Bool}
    {k : Bool → SailM α}
    (hx : LowEqPureAction x) (hf : ∀ s b u, x s = .ok b u → b = false)
    (hk : VBytes P (k false)) : VBytes P (x >>= k) :=
  fun s v t hrel h => by
    obtain ⟨b, u, ox, ok⟩ := bind_ok_elim h
    have hb := hf s b u ox; subst hb
    obtain ⟨_, he, _, hr, _, hmem, _, _⟩ :=
      hx.ok (fun _ => False) s s u u false false (lowEq_refl s) ox ox
    have hru : MemSingleReach s u := .step (.pure_rm hr hmem) (.refl _)
    obtain ⟨hrt, hpt, bt⟩ := hk u v t (hrel.after hru) ok
    refine ⟨hru.trans hrt, (EventsPrefix.of_eq he).trans hpt, fun y => ?_⟩
    rw [← runBytes_congr_left t he]; exact bt y

private theorem vb_ms_read (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (al ip : Bool)
    (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc) :
    VBytes (VaRange false va sz) (AArch64_MemSingle_read__1 va sz acc al ip) :=
  fun s v t hrel h => by
    obtain ⟨hp, hd⟩ :=
      memSingle_read_trace_wb va sz acc al ip s t v hel hrelAcc hrel.1 (hrel.2 s (.refl s)) h
    refine ⟨.step (.read va sz acc al ip s t v hel h) (.refl _), hp, fun b => ?_⟩
    rw [runBytes, hd]; exact traceBytes_one va sz false b

private theorem vb_ms_read0 (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (al : Bool)
    (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc) :
    VBytes (VaRange false va sz) (AArch64_MemSingle_read va sz acc al) := by
  unfold AArch64_MemSingle_read
  exact vb_map _ (vb_ms_read va sz acc al false hel hrelAcc)

private theorem vb_ms_set (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (al ip : Bool)
    (v : BitVec (sz * 8))
    (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc) :
    VBytes (VaRange true va sz) (AArch64_MemSingle_set__1 va sz acc al ip v) :=
  fun s _ t hrel h => by
    obtain ⟨hp, hd⟩ :=
      memSingle_set_trace_wb va sz acc al ip v s t hel hrelAcc hrel.1 (hrel.2 s (.refl s)) h
    refine ⟨.step (.write va sz acc al ip v s t hel h) (.refl _), hp, fun b => ?_⟩
    rw [runBytes, hd]; exact traceBytes_one va sz true b

private theorem vb_ms_set0 (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (al : Bool)
    (v : BitVec (sz * 8))
    (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc) :
    VBytes (VaRange true va sz) (AArch64_MemSingle_set va sz acc al v) := by
  unfold AArch64_MemSingle_set
  exact vb_ms_set va sz acc al false (Sail.BitVec.castWidth v) hel hrelAcc

private theorem yield_of_bind {β : Type} {m : SailM β} {s t : State} {r : ForInStep β}
    (h : (m >>= fun x => pure (ForInStep.yield x)) s = .ok r t) : ∃ b', r = .yield b' := by
  obtain ⟨_, _, _, h⟩ := bind_ok_elim h
  obtain ⟨rfl, _⟩ := pure_ok_elim h
  exact ⟨_, rfl⟩

private theorem vb_forIn {β : Type} (range : IntRange) (init : β)
    (body : Int → β → SailM (ForInStep β))
    (P : Int → VByte → Prop) (hstep : range.step = 1)
    (hf : ∀ i b, VBytes (P i) (body i b))
    (hy : ∀ i b s r t, body i b s = .ok r t → ∃ b', r = .yield b') :
    VBytes (fun x => ∃ i, range.start ≤ i ∧ i ≤ range.stop ∧ P i x) (forIn range init body) := by
  intro s b' t hrel hrun
  change IntRange.forIn'.loop range (fun i _ b => body i b) init range.start _ s = .ok b' t at hrun
  suffices ∀ (b : β) (idx : Int) (al : _) (s : State), RelWB s → range.start ≤ idx →
      IntRange.forIn'.loop range (fun i _ b => body i b) b idx al s = .ok b' t →
      MemSingleReach s t ∧ EventsPrefix s t ∧
        ∀ x, x ∈ runBytes s t ↔ ∃ i, idx ≤ i ∧ i ≤ range.stop ∧ P i x by
    obtain ⟨a, c, d⟩ := this init range.start (by simp) s hrel (Int.le_refl _) hrun
    exact ⟨a, c, fun x => (d x).trans (by
      constructor
      · rintro ⟨i, h1, h2, h3⟩; exact ⟨i, h1, h2, h3⟩
      · rintro ⟨i, h1, h2, h3⟩; exact ⟨i, h1, h2, h3⟩)⟩
  intro b idx al
  induction b, idx, al using IntRange.forIn'.loop.induct range with
  | case1 b idx al mem ih =>
    intro s hrel' hge hr
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left mem] at hr
    have hle : idx ≤ range.stop := by
      have := mem; simp [Membership.mem, hstep] at this; omega
    obtain ⟨st, u, hst, hc⟩ := bind_ok_elim hr
    obtain ⟨hru, hpu, bu⟩ := hf idx b s st u hrel' hst
    obtain ⟨b1, rfl⟩ := hy idx b s st u hst
    obtain ⟨hrt, hpt, bt⟩ := ih b1 u (hrel'.after hru) (by rw [hstep]; omega) hc
    refine ⟨hru.trans hrt, hpu.trans hpt, fun x => ?_⟩
    rw [runBytes_append hpu hpt, List.mem_append, bu x, bt x, hstep]
    constructor
    · rintro (h | ⟨i, h1, h2, h3⟩)
      · exact ⟨idx, Int.le_refl _, hle, h⟩
      · exact ⟨i, by omega, h2, h3⟩
    · rintro ⟨i, h1, h2, h3⟩
      by_cases he : i = idx
      · subst he; exact .inl h3
      · exact .inr ⟨i, by omega, h2, h3⟩
  | case2 b idx al out =>
    intro s _ hge hr
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right out] at hr
    obtain ⟨rfl, rfl⟩ := pure_ok_elim hr
    refine ⟨.refl _, EventsPrefix.refl _, fun x => ?_⟩
    simp only [runBytes_self, List.not_mem_nil, false_iff, not_exists, not_and]
    intro i h1 h2 _
    apply out
    simp [Membership.mem, hstep]
    omega


/-! ## `Mem_read__2` -/

private theorem half_add (size : Nat) (h : size = 2 ∨ size = 4 ∨ size = 8 ∨ size = 16) :
    Sail.Int.toNatChecked (Int.ediv (size : Int) 2) + Sail.Int.toNatChecked
        (Int.ediv (size : Int) 2) = size :=
      by
  rcases h with rfl | rfl | rfl | rfl <;> decide

private theorem orF {P : VByte → Prop} (b : VByte) :
    (P b ∨ False) ↔ P b := ⟨fun h => h.elim id False.elim, Or.inl⟩

@[expose] public section

/-- **A whole data read, ok path.** On Normal write-back memory, a successful release `Mem_read__2`
    (lowest address
first) has explicit bytes exactly `va .. va + size - 1`, reads. -/
theorem memRead2_bytes_wb (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) (ispair : Bool)
    (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc)
    (hsz : size = 1 ∨ size = 2 ∨ size = 4 ∨ size = 8 ∨ size = 16)
    (s t : State) (v : BitVec (size * 8)) (hrel : RelWB s)
    (h1 : Mem_read__2 va size acc ispair false s = .ok v t) :
    MemSingleReach s t ∧ EventsPrefix s t ∧ ∀ b, b ∈ runBytes s t ↔ VaRange false va size b := by
  have hH : VBytes (VaRange false va size) (Mem_read__2 va size acc ispair false) := by
    unfold Mem_read__2
    refine vb_bind_lqp (lqp_bind (lqp_occLabel 1640) fun l => lqp_undefined_Constraint l) fun _ =>
      vb_bind_lqp (lqp_bind (lqp_occLabel 1641) fun l => lqp_map _ (lqp_choose_bv l _)) fun _ =>
      vb_bind_lqp (lqp_ite _ (fun _ => LQPLeaf.ArmFull.Functions.AArch64_UnalignedAccessFaults _ _
                              _)
        (fun _ => lqp_pure false)) fun unf => ?_
    cases unf with
    | true =>
      dsimp only
      exact vb_noOk _ fun s a t h => by
        obtain ⟨_, _, h1, _⟩ := bind_ok_elim h
        obtain ⟨_, _, _, hab⟩ := bind_ok_elim h1
        exact abort_noOk _ _ _ _ _ hab
    | false =>
      dsimp only
      refine vb_congr orF (vb_bind ?_ (fun _ =>
        vb_bind_lqp (LQPLeaf.ArmFull.Functions.BigEndian acc.acctype) fun _ => vb_pure _))
      refine vb_ite _ (fun hc => ?_) fun _ => ?_
      · refine vb_congr ?_ (vb_bind (vb_map _ (vb_ms_read va _ acc _ _ hel hrelAcc)) fun _ =>
          vb_bind (vb_map _ (vb_ms_read _ _ acc _ _ hel hrelAcc)) fun _ => vb_pure _)
        intro b
        have h16 : size = 16 := by simp at hc; omega
        have e := half_add size (by omega)
        generalize Sail.Int.toNatChecked (Int.ediv (size : Int) 2) = h at e ⊢
        subst e
        rw [← vaRange_halves]
        exact or_congr Iff.rfl (orF b)
      refine vb_bind_lqp (lqp_bind (LQPLeaf.ArmFull.Functions.HaveLSE2Ext ()) fun b =>
        lqp_ite _ (fun _ => LQPLeaf.ArmFull.Functions.AllInAlignedQuantity _ _ _)
          (fun _ => lqp_pure false)) fun lse => ?_
      refine vb_ite _ (fun _ => vb_map _ (vb_ms_read va _ acc _ _ hel hrelAcc)) fun _ => ?_
      refine vb_ite _ (fun hpa => ?_) fun _ => ?_
      · refine vb_assert_bind _ _ fun hha => ?_
        refine vb_bind_lqp (lqp_bind (lqp_occLabel 1644) fun l => lqp_map _ (lqp_choose_bv l _)) fun
            _ =>
          vb_bind_lqp (lqp_bind (lqp_occLabel 1645) fun l => lqp_map _ (lqp_choose_bv l _)) fun _ =>
          vb_bind_const_false
            (lqp_bind (LQPLeaf.ArmFull.Functions.HaveLRCPC3Ext ()) fun b => lqp_pure (b && false))
            (fun _ _ _ h => by
              obtain ⟨b, _, _, op⟩ := bind_ok_elim h; obtain ⟨rfl, _⟩ := pure_ok_elim op; exact
                  Bool.and_false b) ?_
        refine vb_congr orF (vb_bind ?_ fun _ => vb_pure _)
        refine vb_ite _ (fun hc => by cases hc) fun _ => ?_
        refine vb_congr ?_ (vb_bind (vb_map _ (vb_ms_read0 va _ acc _ hel hrelAcc)) fun _ =>
          vb_bind (vb_map _ (vb_ms_read0 _ _ acc _ hel hrelAcc)) fun _ => vb_pure _)
        intro b
        have e : size = 2 ∨ size = 4 ∨ size = 8 ∨ size = 16 := by
          rcases hsz with rfl | h | h | h | h
          · exact absurd hha (by decide)
          all_goals omega
        have e2 := half_add size e
        generalize Sail.Int.toNatChecked (Int.ediv (size : Int) 2) = h at e2 ⊢
        subst e2
        rw [← vaRange_halves]
        exact or_congr Iff.rfl (orF b)
      refine vb_ite _ (fun _ => vb_map _ (vb_ms_read va _ acc _ _ hel hrelAcc)) fun _ => ?_
      refine vb_assert_bind _ _ fun hgt => vb_assert_bind _ _ fun hha => ?_
      refine vb_bind_lqp (lqp_bind (lqp_occLabel 1642) fun l => lqp_map _ (lqp_choose_bv l _)) fun _
          =>
        vb_bind_lqp (lqp_bind (lqp_occLabel 1643) fun l => lqp_map _ (lqp_choose_bv l _)) fun _ =>
        vb_bind_const_false
          (lqp_bind (LQPLeaf.ArmFull.Functions.HaveLRCPC3Ext ()) fun b =>
            lqp_bind (lqp_pure (b && ispair)) fun b2 => lqp_pure (b2 && false))
          (fun _ _ _ h => by
            obtain ⟨_, _, _, h⟩ := bind_ok_elim h; obtain ⟨b2, _, _, op⟩ := bind_ok_elim h
            obtain ⟨rfl, _⟩ := pure_ok_elim op; exact Bool.and_false b2) ?_
      refine vb_ite _ (fun hc => by cases hc) fun _ => ?_
      refine vb_congr ?_ (vb_bind (vb_ms_read0 va _ acc _ hel hrelAcc) fun _ =>
        vb_bind_lqp lqp_constrainUnpredictable_devpage2 fun _ =>
        vb_assert_bind _ _ fun _ =>
        vb_congr orF (vb_bind (vb_forIn _ _ _ _ rfl (fun _ _ =>
          vb_congr orF (vb_bind (vb_ms_read0 _ _ acc _ hel hrelAcc) fun _ =>
          vb_bind_lqp (lqp_pure _) fun _ => vb_pure _)) (fun _ _ _ _ _ h => by
          obtain ⟨_, _, _, h⟩ := bind_ok_elim h
          obtain ⟨_, _, _, h⟩ := bind_ok_elim h
          obtain ⟨rfl, _⟩ := pure_ok_elim h
          exact ⟨_, rfl⟩)) fun _ => vb_pure _))
      intro b
      have hs1 : 1 ≤ size := by simp at hgt; omega
      have e : Sail.Int.toNatChecked ((size : Int) - 1) = size - 1 := by
        rw [Sail.Int.toNatChecked_of_nonneg _ (by omega)]; omega
      rw [← vaRange_loop false va size hs1]
      simp only [e]
      exact Iff.rfl
  exact hH s v t hrel h1


/-- **A whole data write, ok path.** On Normal write-back memory, a successful release `Mem_set__2`
    (lowest address
first) has explicit bytes exactly `va .. va + size - 1`, writes. -/
theorem memSet2_bytes_wb (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) (ispair : Bool)
    (v : BitVec (size * 8)) (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc)
    (hsz : size = 1 ∨ size = 2 ∨ size = 4 ∨ size = 8 ∨ size = 16)
    (s t : State) (hrel : RelWB s)
    (h1 : Mem_set__2 va size acc ispair false v s = .ok () t) :
    MemSingleReach s t ∧ EventsPrefix s t ∧ ∀ b, b ∈ runBytes s t ↔ VaRange true va size b := by
  have hH : VBytes (VaRange true va size) (Mem_set__2 va size acc ispair false v) := by
    unfold Mem_set__2
    refine vb_bind_lqp (lqp_bind (lqp_occLabel 1646) fun l => lqp_undefined_Constraint l) fun _ =>
      vb_bind_lqp (lqp_bind (lqp_occLabel 1647) fun l => lqp_choose_bool l) fun _ =>
      vb_bind_lqp (lqp_ite _ (fun _ => LQPLeaf.ArmFull.Functions.AArch64_UnalignedAccessFaults _ _
                              _)
        (fun _ => lqp_pure false)) fun unf => ?_
    cases unf with
    | true =>
      dsimp only
      exact vb_noOk _ fun s a t h => by
        obtain ⟨_, _, h1, _⟩ := bind_ok_elim h
        obtain ⟨_, _, _, hab⟩ := bind_ok_elim h1
        exact abort_noOk _ _ _ _ _ hab
    | false =>
      dsimp only
      refine vb_bind_lqp (LQPLeaf.ArmFull.Functions.BigEndian acc.acctype) fun be =>
        vb_bind_lqp (lqp_ite _ (fun _ => lqp_bind (lqp_assert _ _) fun _ => lqp_pure _)
                     (fun _ => lqp_pure _)) fun w => ?_
      refine vb_ite _ (fun hc => ?_) fun _ => ?_
      · refine vb_assert_bind _ _ fun ha1 => ?_
        refine vb_bind_lqp (lqp_bind (lqp_occLabel 1652) fun l => lqp_map _ (lqp_choose_bv l _)) fun
            _ =>
          vb_bind_lqp (lqp_bind (lqp_occLabel 1653) fun l => lqp_map _ (lqp_choose_bv l _)) fun _ =>
              ?_
        refine vb_congr ?_
            (vb_bind (vb_ms_set va _ acc _ _ _ hel hrelAcc) fun _ => vb_ms_set _ _ acc _ _ _ hel
             hrelAcc)
        intro b
        have h16 : size = 16 := by simp at hc; omega
        have e := half_add size (by omega)
        generalize Sail.Int.toNatChecked (Int.ediv (size : Int) 2) = h at e ⊢
        subst e
        exact vaRange_halves true va h b
      refine vb_bind_lqp (lqp_bind (LQPLeaf.ArmFull.Functions.HaveLSE2Ext ()) fun b =>
        lqp_ite _ (fun _ => LQPLeaf.ArmFull.Functions.AllInAlignedQuantity _ _ _)
          (fun _ => lqp_pure false)) fun lse => ?_
      refine vb_ite _ (fun _ => vb_assert_bind _ _ fun _ => vb_ms_set va _ acc _ _ _ hel hrelAcc)
          fun _ => ?_
      refine vb_ite _ (fun hpa => ?_) fun _ => ?_
      · refine vb_assert_bind _ _ fun ha1 => ?_
        refine vb_bind_lqp (lqp_bind (lqp_occLabel 1650) fun l => lqp_map _ (lqp_choose_bv l _)) fun
            _ =>
          vb_bind_lqp (lqp_bind (lqp_occLabel 1651) fun l => lqp_map _ (lqp_choose_bv l _)) fun _ =>
          vb_assert_bind _ _ fun ha2 => ?_
        refine vb_bind_const_false
          (lqp_bind (LQPLeaf.ArmFull.Functions.HaveLRCPC3Ext ()) fun b => lqp_pure (b && false))
          (fun _ _ _ h => by
            obtain ⟨b, _, _, op⟩ := bind_ok_elim h; obtain ⟨rfl, _⟩ := pure_ok_elim op; exact
                Bool.and_false b) ?_
        refine vb_ite _ (fun hc => by cases hc) fun _ => vb_assert_bind _ _ fun ha3 => ?_
        refine vb_congr ?_
            (vb_bind (vb_ms_set va _ acc _ _ _ hel hrelAcc) fun _ => vb_ms_set _ _ acc _ _ _ hel
             hrelAcc)
        intro b
        have e : size = 2 ∨ size = 4 ∨ size = 8 ∨ size = 16 := by
          rcases hsz with rfl | h | h | h | h
          · exact absurd ha1 (by decide)
          all_goals omega
        have e2 := half_add size e
        generalize Sail.Int.toNatChecked (Int.ediv (size : Int) 2) = h at e2 ⊢
        subst e2
        exact vaRange_halves true va h b
      refine vb_ite _ (fun _ => vb_assert_bind _ _ fun _ => vb_ms_set va _ acc _ _ _ hel hrelAcc)
          fun _ => ?_
      refine vb_assert_bind _ _ fun hgt => ?_
      refine vb_bind_lqp (lqp_bind (lqp_occLabel 1648) fun l => lqp_map _ (lqp_choose_bv l _)) fun _
          =>
        vb_bind_lqp (lqp_bind (lqp_occLabel 1649) fun l => lqp_map _ (lqp_choose_bv l _)) fun _ =>
        vb_bind_const_false
          (lqp_bind (LQPLeaf.ArmFull.Functions.HaveLRCPC3Ext ()) fun b =>
            lqp_bind (lqp_pure (b && ispair)) fun b2 => lqp_pure (b2 && false))
          (fun _ _ _ h => by
            obtain ⟨_, _, _, h⟩ := bind_ok_elim h; obtain ⟨b2, _, _, op⟩ := bind_ok_elim h
            obtain ⟨rfl, _⟩ := pure_ok_elim op; exact Bool.and_false b2) ?_
      refine vb_ite _ (fun hc => by cases hc) fun _ => ?_
      refine vb_congr ?_ (vb_bind (vb_ms_set0 va 1 acc _ _ hel hrelAcc) fun _ =>
        vb_bind_lqp lqp_constrainUnpredictable_devpage2 fun _ =>
        vb_assert_bind _ _ fun _ =>
        vb_congr orF (vb_bind (vb_forIn _ () _ _ rfl (fun _ _ =>
          vb_congr orF (vb_bind (vb_ms_set0 _ 1 acc _ _ hel hrelAcc) fun _ => vb_pure _))
          (fun _ _ _ _ _ h => by
            obtain ⟨_, _, _, h⟩ := bind_ok_elim h
            obtain ⟨rfl, _⟩ := pure_ok_elim h
            exact ⟨_, rfl⟩)) fun _ => vb_pure ()))
      intro b
      have hs1 : 1 ≤ size := by simp at hgt; omega
      rw [← vaRange_loop true va size hs1]
      have e : ((size : Int) - 1) = ((size - 1 : Nat) : Int) := by omega
      simp only [e]
      exact Iff.rfl
  exact hH s () t hrel h1

/-- **A whole data write, ok path.** On Normal write-back memory, a successful release `Mem_set__2`
    (either order) has explicit bytes exactly `va .. va + size - 1`, writes. -/
theorem memSet2_bytes_wb_hi (va : BitVec 64) (size : Nat) (acc : AccessDescriptor)
    (ispair hi : Bool)
    (v : BitVec (size * 8)) (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc)
    (hsz : size = 1 ∨ size = 2 ∨ size = 4 ∨ size = 8 ∨ size = 16)
    (s t : State) (hrel : RelWB s)
    (h1 : Mem_set__2 va size acc ispair hi v s = .ok () t) :
    MemSingleReach s t ∧ EventsPrefix s t ∧ ∀ b, b ∈ runBytes s t ↔ VaRange true va size b := by
  have hH : VBytes (VaRange true va size) (Mem_set__2 va size acc ispair hi v) := by
    unfold Mem_set__2
    refine vb_bind_lqp (lqp_bind (lqp_occLabel 1646) fun l => lqp_undefined_Constraint l) fun _ =>
      vb_bind_lqp (lqp_bind (lqp_occLabel 1647) fun l => lqp_choose_bool l) fun _ =>
      vb_bind_lqp (lqp_ite _ (fun _ => LQPLeaf.ArmFull.Functions.AArch64_UnalignedAccessFaults _ _
                              _)
        (fun _ => lqp_pure false)) fun unf => ?_
    cases unf with
    | true =>
      dsimp only
      exact vb_noOk _ fun s a t h => by
        obtain ⟨_, _, h1, _⟩ := bind_ok_elim h
        obtain ⟨_, _, _, hab⟩ := bind_ok_elim h1
        exact abort_noOk _ _ _ _ _ hab
    | false =>
      dsimp only
      refine vb_bind_lqp (LQPLeaf.ArmFull.Functions.BigEndian acc.acctype) fun be =>
        vb_bind_lqp (lqp_ite _ (fun _ => lqp_bind (lqp_assert _ _) fun _ => lqp_pure _)
                     (fun _ => lqp_pure _)) fun w => ?_
      refine vb_ite _ (fun hc => ?_) fun _ => ?_
      · refine vb_assert_bind _ _ fun ha1 => ?_
        refine vb_bind_lqp (lqp_bind (lqp_occLabel 1652) fun l => lqp_map _ (lqp_choose_bv l _)) fun
            _ =>
          vb_bind_lqp (lqp_bind (lqp_occLabel 1653) fun l => lqp_map _ (lqp_choose_bv l _)) fun _ =>
              ?_
        refine vb_congr ?_
            (vb_bind (vb_ms_set va _ acc _ _ _ hel hrelAcc) fun _ => vb_ms_set _ _ acc _ _ _ hel
             hrelAcc)
        intro b
        have h16 : size = 16 := by simp at hc; omega
        have e := half_add size (by omega)
        generalize Sail.Int.toNatChecked (Int.ediv (size : Int) 2) = h at e ⊢
        subst e
        exact vaRange_halves true va h b
      refine vb_bind_lqp (lqp_bind (LQPLeaf.ArmFull.Functions.HaveLSE2Ext ()) fun b =>
        lqp_ite _ (fun _ => LQPLeaf.ArmFull.Functions.AllInAlignedQuantity _ _ _)
          (fun _ => lqp_pure false)) fun lse => ?_
      refine vb_ite _ (fun _ => vb_assert_bind _ _ fun _ => vb_ms_set va _ acc _ _ _ hel hrelAcc)
          fun _ => ?_
      refine vb_ite _ (fun hpa => ?_) fun _ => ?_
      · refine vb_assert_bind _ _ fun ha1 => ?_
        refine vb_bind_lqp (lqp_bind (lqp_occLabel 1650) fun l => lqp_map _ (lqp_choose_bv l _)) fun
            _ =>
          vb_bind_lqp (lqp_bind (lqp_occLabel 1651) fun l => lqp_map _ (lqp_choose_bv l _)) fun _ =>
          vb_assert_bind _ _ fun ha2 => ?_
        refine vb_bind_lqp
            (lqp_bind (LQPLeaf.ArmFull.Functions.HaveLRCPC3Ext ()) fun b => lqp_pure (b && hi)) fun
                w8 => ?_
        have e : size = 2 ∨ size = 4 ∨ size = 8 ∨ size = 16 := by
          rcases hsz with rfl | h | h | h | h
          · exact absurd ha1 (by decide)
          all_goals omega
        refine vb_ite _ (fun _ => vb_assert_bind _ _ fun ha3 => ?_) fun _ => vb_assert_bind _ _ fun
            ha3 => ?_
        · refine vb_congr ?_ (vb_bind (vb_ms_set _ _ acc _ _ _ hel hrelAcc) fun _ => vb_ms_set va _
                              acc _ _ _ hel hrelAcc)
          intro b
          have e2 := half_add size e
          generalize Sail.Int.toNatChecked (Int.ediv (size : Int) 2) = h at e2 ⊢
          subst e2
          rw [or_comm]
          exact vaRange_halves true va h b
        · refine vb_congr ?_ (vb_bind (vb_ms_set va _ acc _ _ _ hel hrelAcc) fun _ => vb_ms_set _ _
                              acc _ _ _ hel hrelAcc)
          intro b
          have e2 := half_add size e
          generalize Sail.Int.toNatChecked (Int.ediv (size : Int) 2) = h at e2 ⊢
          subst e2
          exact vaRange_halves true va h b
      refine vb_ite _ (fun _ => vb_assert_bind _ _ fun _ => vb_ms_set va _ acc _ _ _ hel hrelAcc)
          fun _ => ?_
      refine vb_assert_bind _ _ fun hgt => ?_
      refine vb_bind_lqp (lqp_bind (lqp_occLabel 1648) fun l => lqp_map _ (lqp_choose_bv l _)) fun _
          =>
        vb_bind_lqp (lqp_bind (lqp_occLabel 1649) fun l => lqp_map _ (lqp_choose_bv l _)) fun _ =>
        vb_bind_lqp (lqp_bind (LQPLeaf.ArmFull.Functions.HaveLRCPC3Ext ()) fun b =>
            lqp_bind (lqp_pure (b && ispair)) fun b2 => lqp_pure (b2 && hi)) fun w11 => ?_
      refine vb_ite _ (fun _ => vb_assert_bind _ _ fun hev => ?_) fun _ => ?_
      · refine vb_congr ?_ (vb_bind (vb_congr orF (vb_bind (vb_forIn _ () _ _ rfl (fun _ _ =>
            vb_congr orF (vb_bind (vb_ms_set0 _ 1 acc _ _ hel hrelAcc) fun _ => vb_pure _))
            (fun _ _ _ _ _ h => yield_of_bind h)) fun _ => vb_pure _)) fun _ =>
          vb_congr orF (vb_bind (vb_forIn _ () _ _ rfl (fun _ _ =>
            vb_congr orF (vb_bind (vb_ms_set0 _ 1 acc _ _ hel hrelAcc) fun _ => vb_pure _))
            (fun _ _ _ _ _ h => yield_of_bind h)) fun _ => vb_pure _))
        intro b
        have hh : Sail.Int.toNatChecked (Int.ediv (size : Int) 2) + Sail.Int.toNatChecked
            (Int.ediv (size : Int) 2)
            = size := by
          simp only [beq_iff_eq] at hev; omega
        have hs1 : 1 < size := by simp at hgt; omega
        generalize Sail.Int.toNatChecked (Int.ediv (size : Int) 2) = h at hh ⊢
        subst hh
        have h1 : 1 ≤ h := by omega
        dsimp only
        rw [vaRange_loop0 true _ h h1, vaRange_loop0 true va h h1, or_comm]
        exact vaRange_halves true va h b
      refine vb_congr ?_ (vb_bind (vb_ms_set0 va 1 acc _ _ hel hrelAcc) fun _ =>
        vb_bind_lqp lqp_constrainUnpredictable_devpage2 fun _ =>
        vb_assert_bind _ _ fun _ =>
        vb_congr orF (vb_bind (vb_forIn _ () _ _ rfl (fun _ _ =>
          vb_congr orF (vb_bind (vb_ms_set0 _ 1 acc _ _ hel hrelAcc) fun _ => vb_pure _))
          (fun _ _ _ _ _ h => by
            obtain ⟨_, _, _, h⟩ := bind_ok_elim h
            obtain ⟨rfl, _⟩ := pure_ok_elim h
            exact ⟨_, rfl⟩)) fun _ => vb_pure ()))
      intro b
      have hs1 : 1 ≤ size := by simp at hgt; omega
      rw [← vaRange_loop true va size hs1]
      have e : ((size : Int) - 1) = ((size - 1 : Nat) : Int) := by omega
      simp only [e]
      exact Iff.rfl
  exact hH s () t hrel h1

end

@[expose] public section

/-! ## Per memory call -/

/-- The data sizes the model's memory interface accepts. -/
def SizeOK (size : Nat) : Prop := size = 1 ∨ size = 2 ∨ size = 4 ∨ size = 8 ∨ size = 16

/-- The accesses of a memory call, `(isWrite, va, len)`. The plain and pair kinds are covered here.
    -/
def memAccs : {α : Type} → Mem.Call α → List (Bool × BitVec 64 × Nat)
  | _, .read va size _ => [(false, va, size)]
  | _, .readP va size _ _ => [(false, va, size)]
  | _, .write va size _ _ => [(true, va, size)]
  | _, .writeP va size _ _ _ => [(true, va, size)]
  | _, .writePO va size _ _ _ _ => [(true, va, size)]
  | _, _ => []

/-- The memory calls `CallEventsV1` covers on the ok path: plain and pair reads and writes of an EL0
    GPR/AdvSIMD
access (writes in either address order), of a size the interface accepts. -/
def MemV1 : {α : Type} → Mem.Call α → Prop
  | _, .read _ _ acc => acc.el = EL0 ∧ isReleaseAccType acc
  | _, .readP _ _ acc _ => acc.el = EL0 ∧ isReleaseAccType acc
  | _, .write _ size acc _ => acc.el = EL0 ∧ isReleaseAccType acc ∧ SizeOK size
  | _, .writeP _ size acc _ _ => acc.el = EL0 ∧ isReleaseAccType acc ∧ SizeOK size
  | _, .writePO _ size acc _ _ _ => acc.el = EL0 ∧ isReleaseAccType acc ∧ SizeOK size
  | _, .setExclusive _ _ => True
  | _, .exclusivePass _ _ => True
  | _, _ => False

end

theorem accBytes_one (w : Bool) (va : BitVec 64) (n : Nat) (b : VByte) :
    b ∈ accBytes [(w, va, n)] ↔ VaRange w va n b := by
  obtain ⟨b1, b2⟩ := b
  simp only [accBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map,
             List.mem_range,
    VaRange, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, rfl, rfl⟩; exact ⟨rfl, i, hi, rfl⟩
  · rintro ⟨rfl, i, hi, rfl⟩; exact ⟨i, hi, rfl, rfl⟩

private theorem vb_read2 (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) (ispair : Bool)
    (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc) (hsz : SizeOK size) :
    VBytes (VaRange false va size) (Mem_read__2 va size acc ispair false) :=
  fun s v t hrel h => memRead2_bytes_wb va size acc ispair hel hrelAcc hsz s t v hrel h

private theorem vb_set2 (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) (ispair : Bool)
    (v : BitVec (size * 8)) (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc)
        (hsz : SizeOK size) :
    VBytes (VaRange true va size) (Mem_set__2 va size acc ispair false v) :=
  fun s _ t hrel h => memSet2_bytes_wb va size acc ispair v hel hrelAcc hsz s t hrel h

private theorem vb_set2_hi (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) (ispair hi : Bool)
    (v : BitVec (size * 8)) (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc)
        (hsz : SizeOK size) :
    VBytes (VaRange true va size) (Mem_set__2 va size acc ispair hi v) :=
  fun s _ t hrel h => memSet2_bytes_wb_hi va size acc ispair hi v hel hrelAcc hsz s t hrel h

private theorem sizeOK_of_assert (size : Nat)
    (h : (((((size == 1) || (size == 2)) || (size == 4)) || (size == 8)) || (size == 16)) = true) :
        SizeOK size :=
      by
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  unfold SizeOK; omega

@[expose] public section

/-- **One memory call, ok path (CallEventsV1).** A covered memory call (`MemV1`) run successfully
    from a state in the
Normal-WB data scope (`RelWB`) appends events whose explicit bytes are exactly the bytes of its
    accesses.

**Vacuous: `RelWB` is unsatisfiable (decision 278); see `Rel2.memCallV1_bytes`.** -/
theorem memCallV1_bytes {α : Type} (c : Mem.Call α) (hc : MemV1 c) (s : State) (hrel : RelWB s)
    (v : α) (t : State)
    (h : c.run s = .ok v t) :
    EventsPrefix s t ∧ ∀ b, b ∈ runBytes s t ↔ b ∈ accBytes (memAccs c) := by
  cases c with
  | read va size acc =>
    obtain ⟨hel, hra⟩ := hc
    have hv : VBytes (VaRange false va size) (Mem.Call.run (.read va size acc)) := by
      simp only [Mem.Call.run, Mem_read]
      exact vb_assert_bind _ _ fun ha => vb_map _
          (vb_read2 va size acc false hel hra (sizeOK_of_assert size ha))
    obtain ⟨_, p, b⟩ := hv s v t hrel h
    exact ⟨p, fun x => (b x).trans (accBytes_one false va size x).symm⟩
  | readP va size acc ip =>
    obtain ⟨hel, hra⟩ := hc
    have hv : VBytes (VaRange false va size) (Mem.Call.run (.readP va size acc ip)) := by
      simp only [Mem.Call.run, Mem_read__1]
      exact vb_assert_bind _ _ fun ha => vb_map _
          (vb_read2 va size acc ip hel hra (sizeOK_of_assert size ha))
    obtain ⟨_, p, b⟩ := hv s v t hrel h
    exact ⟨p, fun x => (b x).trans (accBytes_one false va size x).symm⟩
  | write va size acc w =>
    obtain ⟨hel, hra, hsz⟩ := hc
    have hv : VBytes (VaRange true va size) (Mem.Call.run (.write va size acc w)) := by
      simp only [Mem.Call.run, Mem_set]
      exact vb_set2 va size acc false _ hel hra hsz
    obtain ⟨_, p, b⟩ := hv s v t hrel h
    exact ⟨p, fun x => (b x).trans (accBytes_one true va size x).symm⟩
  | writeP va size acc ip w =>
    obtain ⟨hel, hra, hsz⟩ := hc
    have hv : VBytes (VaRange true va size) (Mem.Call.run (.writeP va size acc ip w)) := by
      simp only [Mem.Call.run, Mem_set__1]
      exact vb_set2 va size acc ip _ hel hra hsz
    obtain ⟨_, p, b⟩ := hv s v t hrel h
    exact ⟨p, fun x => (b x).trans (accBytes_one true va size x).symm⟩
  | writePO va size acc ip hi w =>
    obtain ⟨hel, hra, hsz⟩ := hc
    have hv : VBytes (VaRange true va size) (Mem.Call.run (.writePO va size acc ip hi w)) := by
      simp only [Mem.Call.run]
      exact vb_set2_hi va size acc ip hi _ hel hra hsz
    obtain ⟨_, p, b⟩ := hv s v t hrel h
    exact ⟨p, fun x => (b x).trans (accBytes_one true va size x).symm⟩
  | setExclusive va sz =>
    obtain ⟨hp, hd⟩ := setExclusive_events_clean va sz s t hrel.1 h
    exact ⟨hp, fun x => by simp [runBytes, hd, traceBytes, memAccs, accBytes]⟩
  | exclusivePass va sz =>
    obtain ⟨hp, hd⟩ := exclusivePass_events_clean va sz s t v hrel.1 h
    exact ⟨hp, fun x => by simp [runBytes, hd, traceBytes, memAccs, accBytes]⟩
  | _ => exact hc.elim

end


/-! ## The ok-path lift (decision 233) -/

@[expose] public section

/-- One call's events against its accesses, ok path only. -/
def CallBytesOk (A : AccFn) {α : Type} (c : Call α) (s : State) : Prop :=
  ∀ v t, c.run s = .ok v t → EventsPrefix s t ∧ ∀ b, b ∈ runBytes s t ↔ b ∈ accBytes (A s.regs c)

/-- `CallBytesOk` at every call the real run of `p` from `s` reaches, and every reached draw is
    safe. -/
noncomputable def CallsBytesOk (A : AccFn) : Prog → State → Prop
  | .done, _ => True
  | .setRegs g _ _ k, s => CallsBytesOk A k { s with regs := g s s.regs }
  | .bump site k, s => CallsBytesOk A k (bumpState site s)
  | .skip ks k, s => CallsBytesOk A k (skipState (ks s.regs) s)
  | .peek f k, s => CallsBytesOk A (k (f s.regs)) s
  | .choose site u k, s =>
    u.Safe ∧ match u.run (nextLabel site s) (bumpState site s) with
      | .ok v s' => CallsBytesOk A (k v) s'
      | .error _ _ => True
  | .test c t e, s => if c s then CallsBytesOk A t s else CallsBytesOk A e s
  | .call c k, s =>
    CallBytesOk A (c s) s ∧ match (c s).run s with
      | .ok v s' => CallsBytesOk A (k v) s'
      | .error _ _ => True
  | .raise _, _ => True

end

@[expose] public section

/-- **The ok-path lift (CallEventsV1).** If every call a successful real run reaches meets
    `CallBytesOk`, the run's
explicit data bytes are exactly the bytes of its call log. -/
theorem prog_callBytesOk (A : AccFn) (p : Prog) (s : State) (h : CallsBytesOk A p s) (t : State)
    (hrun : Prog.runWith (fun c => c.run) p s = .ok () t) :
    EventsPrefix s t ∧ ∀ b, b ∈ runBytes s t ↔ b ∈ accBytes (accLog (fun c => c.run) A p s) := by
  induction p generalizing s with
  | done =>
    simp only [Prog.runWith, EStateM.Result.ok.injEq, true_and] at hrun
    subst hrun
    exact ⟨EventsPrefix.refl s, by simp [runBytes_self, accLog, accBytes]⟩
  | setRegs g fp frames k ih =>
    simp only [Prog.runWith, accLog] at hrun ⊢
    exact tr_ok (s' := { s with regs := g s s.regs }) rfl (ih _ h hrun)
  | bump site k ih =>
    simp only [Prog.runWith, accLog] at hrun ⊢
    exact tr_ok (bump_events site s) (ih _ h hrun)
  | skip ks k ih =>
    simp only [Prog.runWith, accLog] at hrun ⊢
    exact tr_ok (skip_events _ s) (ih _ h hrun)
  | peek f k ih =>
    simp only [Prog.runWith, accLog] at hrun ⊢
    exact ih (f s.regs) s h hrun
  | choose site u k ih =>
    simp only [CallsBytesOk] at h
    obtain ⟨hu, hk⟩ := h
    obtain ⟨v, hv⟩ := undef_pure u hu (nextLabel site s) (bumpState site s)
    simp only [hv] at hk
    simp only [Prog.runWith, accLog, hv] at hrun ⊢
    exact tr_ok (bump_events site s) (ih v _ hk hrun)
  | test c t' e' iht ihe =>
    simp only [CallsBytesOk] at h
    simp only [Prog.runWith, accLog] at hrun ⊢
    cases hc : c s
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h hrun ⊢
      exact ihe s h hrun
    · simp only [hc, ↓reduceIte] at h hrun ⊢
      exact iht s h hrun
  | call c k ih =>
    simp only [CallsBytesOk] at h
    obtain ⟨hok, hk⟩ := h
    simp only [Prog.runWith, accLog] at hrun ⊢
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

end

end IsaWitness.Std.Leak
