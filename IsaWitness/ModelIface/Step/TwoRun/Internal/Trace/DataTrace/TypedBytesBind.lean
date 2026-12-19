/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedBytesDefs
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.ReadContract
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.FaultCutCompose

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false

private theorem runBytes_self (s : State) : runBytes s s = [] := by
  simp [runBytes, eventDelta, dataVATraceV2_nil, traceBytes]
private theorem runBytes_congr_left {s s' : State} (t : State) (h : s'.events = s.events) :
    runBytes s' t = runBytes s t := by
  simp only [runBytes, eventDelta, h]
variable {W : Footprint} {sX : State}

theorem vb_congr {α : Type} {P Q : VByte → Prop} {m : SailM α} (h : ∀ b, P b ↔ Q b) (hm : Bytes W sX
  P m) :
    Bytes W sX Q m :=
  fun s v t hr hrun => let ⟨a, b, c⟩ := hm s v t hr hrun; ⟨a, b, fun x => (c x).trans (h x)⟩

theorem vb_noOk {α : Type} (P : VByte → Prop) {m : SailM α} (hno : ∀ s a t, m s ≠ .ok a t) : Bytes W
  sX P m :=
  fun s v t _ h => (hno s v t h).elim

theorem vb_pure {α : Type} (a : α) : Bytes W sX (fun _ => False) (Pure.pure a : SailM α) :=
  fun s _ t hi h => by
    obtain ⟨rfl, rfl⟩ := pure_ok_elim h
    exact ⟨hi, EventsPrefix.refl _, fun b => by simp [runBytes_self]⟩

theorem vb_bind {α β : Type} {P Q : VByte → Prop} {x : SailM α} {k : α → SailM β}
    (hx : Bytes W sX P x) (hk : ∀ a, Bytes W sX Q (k a)) : Bytes W sX (fun b => P b ∨ Q b) (x >>= k)
      :=
  fun s b t hrel h => by
    obtain ⟨a, u, ox, ok⟩ := bind_ok_elim h
    obtain ⟨hru, hpu, bu⟩ := hx s a u hrel ox
    obtain ⟨hrt, hpt, bt⟩ := hk a u b t (hru) ok
    refine ⟨hrt, hpu.trans hpt, fun y => ?_⟩
    rw [runBytes_split hpu hpt, List.mem_append, bu y, bt y]

theorem vb_map {α β : Type} {P : VByte → Prop} (f : α → β) {m : SailM α} (hm : Bytes W sX P m) :
    Bytes W sX P (f <$> m) :=
  fun s b t hrel h => by
    simp only [Functor.map, EStateM.map] at h
    cases om : m s with
    | error _ _ => rw [om] at h; cases h
    | ok a u => rw [om] at h; cases h; exact hm s a t hrel om

theorem vb_ite {α : Type} {P : VByte → Prop} (c : Prop) [Decidable c] {t e : SailM α}
    (ht : c → Bytes W sX P t) (he : ¬ c → Bytes W sX P e) : Bytes W sX P (if c then t else e) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ht hc
  · simp only [hc, ↓reduceIte]; exact he hc

theorem vb_assert_bind {α : Type} {P : VByte → Prop} (c : Bool) (msg : String) {k : Unit → SailM α}
    (hk : c = true → Bytes W sX P (k ())) : Bytes W sX P (ArmFull.assert c msg >>= k) :=
  fun s v t hrel h => by
    obtain ⟨_, u, oa, ok⟩ := bind_ok_elim h
    obtain ⟨hc, rfl⟩ := assert_ok_elim _ _ oa
    exact hk hc _ v t hrel ok

theorem vb_forIn {β : Type} (range : IntRange) (init : β) (body : Int → β → SailM (ForInStep β))
    (P : Int → VByte → Prop) (hstep : range.step = 1)
    (hf : ∀ i b, Bytes W sX (P i) (body i b))
    (hy : ∀ i b s r t, body i b s = .ok r t → ∃ b', r = .yield b') :
    Bytes W sX (fun x => ∃ i, range.start ≤ i ∧ i ≤ range.stop ∧ P i x) (forIn range init body) :=
      by
  intro s b' t hrel hrun
  change IntRange.forIn'.loop range (fun i _ b => body i b) init range.start _ s = .ok b' t at hrun
  suffices ∀ (b : β) (idx : Int) (al : _) (s : State), ExecInvW W sX s → range.start ≤ idx →
      IntRange.forIn'.loop range (fun i _ b => body i b) b idx al s = .ok b' t →
      ExecInvW W sX t ∧ EventsPrefix s t ∧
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
    obtain ⟨hrt, hpt, bt⟩ := ih b1 u (hru) (by rw [hstep]; omega) hc
    refine ⟨hrt, hpu.trans hpt, fun x => ?_⟩
    rw [runBytes_split hpu hpt, List.mem_append, bu x, bt x, hstep]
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
    simp only [runBytes_self, List.not_mem_nil, false_iff, not_exists, not_and]
    intro i h1 h2 _
    apply out
    simp [Membership.mem, hstep]
    omega

namespace ReadContract
variable {D : State → Prop} (o : ReadContract D)
include o
theorem vb_before {α β : Type} {P : VByte → Prop} {x : SailM α} {k : α → SailM β}
    {Q : α → Prop} (hx : ∀ s, ExecInvW W sX s → Runs x s (fun a t => Q a ∧ Frame s t))
    (hk : ∀ a, Q a → Bytes W sX P (k a)) : Bytes W sX P (x >>= k) := by
  intro s v t inv hr
  obtain ⟨a, u, ox, ok⟩ := bind_ok_elim hr
  obtain ⟨a', u', he, ha, hf⟩ := hx s inv
  rw [ox] at he
  cases he
  have hu : ExecInvW W sX u := o.same hf.1 hf.2.1 hf.2.2.2.2.2.2 inv
  obtain ⟨ht, hp, hb⟩ := hk a ha u v t hu ok
  exact ⟨ht, (EventsPrefix.of_eq hf.2.2.1).trans hp, fun y => by
    rw [← runBytes_congr_left t hf.2.2.1]; exact hb y⟩

theorem vb_draw {α β : Type} {P : VByte → Prop} {x : SailM α} {k : α → SailM β}
    (hx : FrameOk x) (hk : ∀ a, Bytes W sX P (k a)) : Bytes W sX P (x >>= k) := by
  refine vb_before o (Q := fun _ => True) ?_ (fun a _ => hk a)
  intro s _
  obtain ⟨v, t, h, f⟩ := hx s
  exact ⟨v, t, h, trivial, f⟩
theorem vb_false {α : Type} {P : VByte → Prop} {x : SailM Bool} {k : Bool → SailM α}
    (hx : ∀ s, ExecInvW W sX s → Runs x s (fun b t => b = false ∧ Frame s t))
    (hk : Bytes W sX P (k false)) : Bytes W sX P (x >>= k) :=
  vb_before o (Q := fun b => b = false) hx (fun _ h => h.symm ▸ hk)

end ReadContract

variable (o : ReadOpen)
include o
theorem vb_before {α β : Type} {P : VByte → Prop} {x : SailM α} {k : α → SailM β}
    {Q : α → Prop} (hx : ∀ s, ExecInvW W sX s → Runs x s (fun a t => Q a ∧ Frame s t))
    (hk : ∀ a, Q a → Bytes W sX P (k a)) : Bytes W sX P (x >>= k) :=
  ReadContract.vb_before o.asContract hx hk

theorem vb_draw {α β : Type} {P : VByte → Prop} {x : SailM α} {k : α → SailM β}
    (hx : FrameOk x) (hk : ∀ a, Bytes W sX P (k a)) : Bytes W sX P (x >>= k) :=
  ReadContract.vb_draw o.asContract hx hk

theorem vb_false {α : Type} {P : VByte → Prop} {x : SailM Bool} {k : Bool → SailM α}
    (hx : ∀ s, ExecInvW W sX s → Runs x s (fun b t => b = false ∧ Frame s t))
    (hk : Bytes W sX P (k false)) : Bytes W sX P (x >>= k) :=
  ReadContract.vb_false o.asContract hx hk

end IsaWitness.Std.Leak.TypedMem
