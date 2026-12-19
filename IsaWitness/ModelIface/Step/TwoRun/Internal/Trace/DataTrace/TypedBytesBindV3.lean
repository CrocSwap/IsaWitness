/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.CycleExplicitV3Compat
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedBytesDefsV3
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TraceBind

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false
private theorem runBytesV3_self (s : State) : runBytesV3 s s = [] := by
  simp [runBytesV3, eventDelta, dataVATraceV3_nil, traceBytes]

private theorem runBytesV3_congr_left {s s' : State} (t : State) (h : s'.events = s.events) :
    runBytesV3 s' t = runBytesV3 s t := by
  simp only [runBytesV3, eventDelta, h]

private theorem runBytesV3_append {s m t : State} (h1 : EventsPrefix s m) (h2 : EventsPrefix m t) :
    runBytesV3 s t = runBytesV3 s m ++ runBytesV3 m t := by
  simp only [runBytesV3, EventsPrefix.eventDelta_append h1 h2, dataVATraceV3_append, traceBytes,
    List.flatMap_append]

variable {W : Footprint} {sX : State}

theorem v3_congr {α : Type} {P Q : VByte → Prop} {m : SailM α} (h : ∀ b, P b ↔ Q b) (hm : BytesV3 W
  sX P m) :
    BytesV3 W sX Q m :=
  fun s v t hr hrun => let ⟨a, b, c⟩ := hm s v t hr hrun; ⟨a, b, fun x => (c x).trans (h x)⟩

theorem v3_noOk {α : Type} (P : VByte → Prop) {m : SailM α} (hno : ∀ s a t, m s ≠ .ok a t) : BytesV3
  W sX P m :=
  fun s v t _ h => (hno s v t h).elim

theorem v3_pure {α : Type} (a : α) : BytesV3 W sX (fun _ => False) (Pure.pure a : SailM α) :=
  fun s _ t hi h => by
    obtain ⟨rfl, rfl⟩ := pure_ok_elim h
    exact ⟨hi, EventsPrefix.refl _, fun b => by simp [runBytesV3_self]⟩

theorem v3_bind {α β : Type} {P Q : VByte → Prop} {x : SailM α} {k : α → SailM β}
    (hx : BytesV3 W sX P x) (hk : ∀ a, BytesV3 W sX Q (k a)) : BytesV3 W sX (fun b => P b ∨ Q b) (x
      >>= k) :=
  fun s b t hrel h => by
    obtain ⟨a, u, ox, ok⟩ := bind_ok_elim h
    obtain ⟨hru, hpu, bu⟩ := hx s a u hrel ox
    obtain ⟨hrt, hpt, bt⟩ := hk a u b t (hru) ok
    refine ⟨hrt, hpu.trans hpt, fun y => ?_⟩
    rw [runBytesV3_append hpu hpt, List.mem_append, bu y, bt y]

theorem v3_map {α β : Type} {P : VByte → Prop} (f : α → β) {m : SailM α} (hm : BytesV3 W sX P m) :
    BytesV3 W sX P (f <$> m) :=
  fun s b t hrel h => by
    simp only [Functor.map, EStateM.map] at h
    cases om : m s with
    | error _ _ => rw [om] at h; cases h
    | ok a u => rw [om] at h; cases h; exact hm s a t hrel om

theorem v3_ite {α : Type} {P : VByte → Prop} (c : Prop) [Decidable c] {t e : SailM α}
    (ht : c → BytesV3 W sX P t) (he : ¬ c → BytesV3 W sX P e) : BytesV3 W sX P (if c then t else e)
      := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ht hc
  · simp only [hc, ↓reduceIte]; exact he hc

theorem v3_assert_bind {α : Type} {P : VByte → Prop} (c : Bool) (msg : String) {k : Unit → SailM α}
    (hk : c = true → BytesV3 W sX P (k ())) : BytesV3 W sX P (ArmFull.assert c msg >>= k) :=
  fun s v t hrel h => by
    obtain ⟨_, u, oa, ok⟩ := bind_ok_elim h
    obtain ⟨hc, rfl⟩ := assert_ok_elim _ _ oa
    exact hk hc _ v t hrel ok

theorem v3_forIn {β : Type} (range : IntRange) (init : β) (body : Int → β → SailM (ForInStep β))
    (P : Int → VByte → Prop) (hstep : range.step = 1)
    (hf : ∀ i b, BytesV3 W sX (P i) (body i b))
    (hy : ∀ i b s r t, body i b s = .ok r t → ∃ b', r = .yield b') :
    BytesV3 W sX (fun x => ∃ i, range.start ≤ i ∧ i ≤ range.stop ∧ P i x) (forIn range init body) :=
      by
  intro s b' t hrel hrun
  change IntRange.forIn'.loop range (fun i _ b => body i b) init range.start _ s = .ok b' t at hrun
  suffices ∀ (b : β) (idx : Int) (al : _) (s : State), ExecInvW W sX s → range.start ≤ idx →
      IntRange.forIn'.loop range (fun i _ b => body i b) b idx al s = .ok b' t →
      ExecInvW W sX t ∧ EventsPrefix s t ∧
        ∀ x, x ∈ runBytesV3 s t ↔ ∃ i, idx ≤ i ∧ i ≤ range.stop ∧ P i x by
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
    obtain ⟨hrt, hpt, bt⟩ := ih b1 u (hru) (by rw [hstep]; omega) hc
    refine ⟨hrt, hpu.trans hpt, fun x => ?_⟩
    rw [runBytesV3_append hpu hpt, List.mem_append, bu x, bt x, hstep]
    constructor
    · rintro (h | ⟨i, h1, h2, h3⟩)
      · exact ⟨idx, Int.le_refl _, hle, h⟩
      · exact ⟨i, by omega, h2, h3⟩
    · rintro ⟨i, h1, h2, h3⟩
      by_cases he : i = idx
      · subst he; exact .inl h3
      · exact .inr ⟨i, by omega, h2, h3⟩
  | case2 b idx al out =>
    intro s hi hge hr
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right out] at hr
    obtain ⟨rfl, rfl⟩ := pure_ok_elim hr
    refine ⟨hi, EventsPrefix.refl _, fun x => ?_⟩
    simp only [runBytesV3_self, List.not_mem_nil, false_iff, not_exists, not_and]
    intro i h1 h2 _
    apply out
    simp [Membership.mem, hstep]
    omega

end IsaWitness.Std.Leak.TypedMem
