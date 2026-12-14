/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.DataVATraceV3
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.SveDataEvent
public import IsaWitness.ModelIface.Step.Shims

/-! # D369/A26/D1046: DC ZVA byte writes carry no SVE data event (M7 L3B) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.Step.StepFacts]

private theorem bind_ok_elim {α β : Type} {x : SailM α} {k : α → SailM β} {s t : State} {b : β}
    (h : (x >>= k) s = .ok b t) : ∃ a u, x s = .ok a u ∧ k a u = .ok b t := by
  change EStateM.bind x k s = .ok b t at h
  cases ox : x s with
  | error e u => simp [EStateM.bind, ox] at h
  | ok a u => simp [EStateM.bind, ox] at h; exact ⟨a, u, rfl, h⟩

private theorem pure_ok_elim {α : Type} {a v : α} {s t : State}
    (h : (Pure.pure a : SailM α) s = .ok v t) : v = a ∧ t = s := by
  simp only [Pure.pure, EStateM.pure] at h
  cases h; exact ⟨rfl, rfl⟩

/-- Append-only event prefix relation (local to M7 DcZvaV3). -/
def EventsPrefixZva (s t : State) : Prop :=
  ∃ δ : List Event, t.events.toList = s.events.toList ++ δ

theorem EventsPrefixZva.refl (s : State) : EventsPrefixZva s s := ⟨[], by simp⟩

theorem EventsPrefixZva.of_append {s t : State} {δ : List Event}
    (h : t.events.toList = s.events.toList ++ δ) : EventsPrefixZva s t := ⟨δ, h⟩

theorem EventsPrefixZva.of_eq {s t : State} (h : t.events = s.events) : EventsPrefixZva s t :=
  ⟨[], by rw [h, List.append_nil]⟩

theorem EventsPrefixZva.trans {s m t : State}
    (h1 : EventsPrefixZva s m) (h2 : EventsPrefixZva m t) : EventsPrefixZva s t := by
  obtain ⟨d1, e1⟩ := h1; obtain ⟨d2, e2⟩ := h2
  exact ⟨d1 ++ d2, by rw [e2, e1, List.append_assoc]⟩

theorem eventDelta_of_append_zva {s t : State} {δ : List Event}
    (h : t.events.toList = s.events.toList ++ δ) : eventDelta s t = δ := by
  unfold eventDelta
  rw [Array.toList_extract, show s.events.size = s.events.toList.length from rfl,
    show t.events.size = t.events.toList.length from rfl, h, List.length_append]
  simp only [List.extract_eq_take_drop, List.drop_left, Nat.add_sub_cancel_left, List.take_length]

theorem EventsPrefixZva.eventDelta_append {s m t : State}
    (h1 : EventsPrefixZva s m) (h2 : EventsPrefixZva m t) :
    eventDelta s t = eventDelta s m ++ eventDelta m t := by
  obtain ⟨d1, e1⟩ := h1; obtain ⟨d2, e2⟩ := h2
  have e3 : t.events.toList = s.events.toList ++ (d1 ++ d2) := by
    rw [e2, e1, List.append_assoc]
  rw [eventDelta_of_append_zva e1, eventDelta_of_append_zva e2, eventDelta_of_append_zva e3]

/-- No event in the delta from `s` to `t` is an SVE data event. -/
def NoSveDataZva (s t : State) : Prop :=
  ∀ e ∈ eventDelta s t, sveDataEvent e = false

/-- **One DCZero byte, V3**: registers kept, empty V3 trace, no SVE data event. -/
theorem physMemWrite_dcZeroV3 (ad : AddressDescriptor) (acc : AccessDescriptor)
    (v : BitVec (8 * 1)) (hk : acc.acctype = .AccessType_DCZero)
    (s t : State) (ret : PhysMemRetStatus)
    (h : PhysMemWrite ad 1 acc none v s = .ok ret t) :
    t.regs = s.regs ∧ EventsPrefixZva s t ∧
      dataVATraceV3 (eventDelta s t) = [] ∧ NoSveDataZva s t := by
  unfold PhysMemWrite at h
  dsimp only at h
  split at h
  · next hc => simp at hc
  · split at h
    · obtain ⟨_, ht⟩ := pure_ok_elim h
      rw [ht]
      exact ⟨rfl, EventsPrefixZva.refl _, by simp [eventDelta, dataVATraceV3],
        fun e he => by simp [eventDelta] at he⟩
    · obtain ⟨w, u, o, h'⟩ := bind_ok_elim h
      obtain ⟨_, ht⟩ := pure_ok_elim h'
      rw [ht]
      let req := write_request acc none 1 ad.vaddress ad.paddress.address (Sail.BitVec.castWidth v)
      have hr := Mem.Store.sailMemWrite_run req (Sail.BitVec.castWidth v) rfl s
      have ho : (PreSail.sail_mem_write req : SailM _) s = .ok w u := o
      rw [hr] at ho
      cases ho
      let ev : Event :=
        .memWrite req.pa.toNat 1 (req.va.map (·.toNat)) req.access_kind req.value req.tag
      have ha : (s.events.push ev).toList = s.events.toList ++ [ev] := by simp
      refine ⟨rfl, EventsPrefixZva.of_append ha, ?_, ?_⟩
      · rw [eventDelta_of_append_zva ha]
        simp [ev, req, dataVATraceV3, write_request, AccessDescriptor_to_Access_kind, hk,
          isExplicitV3]
      · intro e he
        rw [eventDelta_of_append_zva ha] at he
        simp only [List.mem_singleton] at he
        subst he
        simp [ev, req, sveDataEvent, write_request, AccessDescriptor_to_Access_kind, hk]

/-- **The zeroing loop, V3**: registers fixed, empty V3 trace, no SVE data event. -/
theorem dz_forInV3 {β : Type} (range : IntRange) (init : β)
    (body : Int → β → SailM (ForInStep β)) (R : Regs)
    (hb : ∀ i b s r t, s.regs = R → body i b s = .ok r t →
      t.regs = R ∧ EventsPrefixZva s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧ NoSveDataZva s t) :
    ∀ s b' t, s.regs = R → forIn range init body s = .ok b' t →
      t.regs = R ∧ EventsPrefixZva s t ∧
        dataVATraceV3 (eventDelta s t) = [] ∧ NoSveDataZva s t := by
  intro s b' t hs hrun
  change IntRange.forIn'.loop range (fun i _ b => body i b) init range.start _ s = .ok b' t at hrun
  suffices ∀ (b : β) (idx : Int) (al : _) (s : State), s.regs = R →
      IntRange.forIn'.loop range (fun i _ b => body i b) b idx al s = .ok b' t →
      t.regs = R ∧ EventsPrefixZva s t ∧
        dataVATraceV3 (eventDelta s t) = [] ∧ NoSveDataZva s t from
    this init range.start _ s hs hrun
  intro b idx al
  induction b, idx, al using IntRange.forIn'.loop.induct range with
  | case1 b idx al mem ih =>
    intro s hs hr
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left mem] at hr
    obtain ⟨st, u, hst, hc⟩ := bind_ok_elim hr
    obtain ⟨hru, hpu, du, nsu⟩ := hb idx b s st u hs hst
    cases st with
    | done a =>
      obtain ⟨_, ht⟩ := pure_ok_elim hc
      rw [ht]
      exact ⟨hru, hpu, du, nsu⟩
    | yield a =>
      obtain ⟨hrt, hpt, dt, nst⟩ := ih a u hru hc
      refine ⟨hrt, hpu.trans hpt, ?_, ?_⟩
      · rw [hpu.eventDelta_append hpt, show dataVATraceV3 (eventDelta s u ++ eventDelta u t) =
          dataVATraceV3 (eventDelta s u) ++ dataVATraceV3 (eventDelta u t) by
          simp [dataVATraceV3, List.filterMap_append], du, dt]; rfl
      · intro e he
        rw [hpu.eventDelta_append hpt, List.mem_append] at he
        rcases he with h1 | h2
        · exact nsu e h1
        · exact nst e h2
  | case2 b idx al out =>
    intro s hs hr
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right out] at hr
    obtain ⟨_, ht⟩ := pure_ok_elim hr
    rw [ht]
    exact ⟨hs, EventsPrefixZva.refl _, by simp [eventDelta, dataVATraceV3],
      fun e he => by simp [eventDelta] at he⟩

end IsaWitness.Std.Leak
