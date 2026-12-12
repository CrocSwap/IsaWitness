/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1NonMem
public import IsaWitness.Std.UserView.Leak.Internal.Leak.NoSveTraceEq
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Lift
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleExplicitV2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleExplicitV3
import all IsaWitness.Std.UserView.Leak.Internal.Leak.DataVATraceV3
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import IsaWitness.Std.Arch.Memory.Internal.StoreProof

/-! # D369/A26: DC ZVA byte writes carry no SVE data event

A byte-sized `PhysMemWrite` with access type `DCZero` logs at most one event, with the DCZero access kind. That
kind is neither explicit, nor AdvSIMD, nor SVE. So the V3 data trace of the write is empty and it carries no SVE
data event (`physMemWrite_dcZeroV3`). This needs no `DataMemRelease`; only the access type is used. The zeroing loop
preserves this (`dz_forInV3`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false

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

public section

/-- **One DCZero byte, V3**: registers kept, empty V3 trace, no SVE data event. -/
theorem physMemWrite_dcZeroV3 (ad : AddressDescriptor) (acc : AccessDescriptor) (v : BitVec (8 * 1))
    (hk : acc.acctype = .AccessType_DCZero) (s t : State) (ret : PhysMemRetStatus)
    (h : PhysMemWrite ad 1 acc none v s = .ok ret t) :
    t.regs = s.regs ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧ NoSveData s t := by
  suffices H : t.regs = s.regs ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧
      dataVATraceV2 (eventDelta s t) = [] by
    exact ⟨H.1, H.2.1, H.2.2.1, noSveData_of_traceEq (H.2.2.1.trans H.2.2.2.symm)⟩
  unfold PhysMemWrite at h
  dsimp only at h
  split at h
  · next hc => simp at hc
  · split at h
    · obtain ⟨_, ht⟩ := pure_ok_elim h
      rw [ht]
      exact ⟨rfl, EventsPrefix.refl _, by simp [eventDelta, dataVATraceV3],
        by simp [eventDelta, dataVATraceV2_nil]⟩
    · obtain ⟨w, u, o, h'⟩ := bind_ok_elim h
      obtain ⟨_, ht⟩ := pure_ok_elim h'
      rw [ht]
      let req := write_request acc none 1 ad.vaddress ad.paddress.address (Sail.BitVec.castWidth v)
      have hr := Mem.Store.sailMemWrite_run req (Sail.BitVec.castWidth v) rfl s
      have ho : (PreSail.sail_mem_write req : SailM _) s = .ok w u := o
      rw [hr] at ho
      cases ho
      let ev : Event := .memWrite req.pa.toNat 1 (req.va.map (·.toNat)) req.access_kind req.value req.tag
      have ha : (s.events.push ev).toList = s.events.toList ++ [ev] := by simp
      refine ⟨rfl, EventsPrefix.of_append ha, ?_, ?_⟩
      · rw [eventDelta_of_append ha]
        simp [ev, req, dataVATraceV3, write_request, AccessDescriptor_to_Access_kind, hk, isExplicitV3]
      · rw [eventDelta_of_append ha]
        simp [ev, req, dataVATraceV2, write_request, AccessDescriptor_to_Access_kind, hk, isExplicitV2]

/-- **The zeroing loop, V3**: registers fixed, empty V3 trace, no SVE data event. -/
theorem dz_forInV3 {β : Type} (range : IntRange) (init : β) (body : Int → β → SailM (ForInStep β))
    (R : Regs)
    (hb : ∀ i b s r t, s.regs = R → body i b s = .ok r t →
      t.regs = R ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = []) :
    ∀ s b' t, s.regs = R → forIn range init body s = .ok b' t →
      t.regs = R ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] := by
  intro s b' t hs hrun
  change IntRange.forIn'.loop range (fun i _ b => body i b) init range.start _ s = .ok b' t at hrun
  suffices ∀ (b : β) (idx : Int) (al : _) (s : State), s.regs = R →
      IntRange.forIn'.loop range (fun i _ b => body i b) b idx al s = .ok b' t →
      t.regs = R ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] from
    this init range.start _ s hs hrun
  intro b idx al
  induction b, idx, al using IntRange.forIn'.loop.induct range with
  | case1 b idx al mem ih =>
    intro s hs hr
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left mem] at hr
    obtain ⟨st, u, hst, hc⟩ := bind_ok_elim hr
    obtain ⟨hru, hpu, du⟩ := hb idx b s st u hs hst
    cases st with
    | done a =>
      obtain ⟨_, ht⟩ := pure_ok_elim hc
      rw [ht]
      exact ⟨hru, hpu, du⟩
    | yield a =>
      obtain ⟨hrt, hpt, dt⟩ := ih a u hru hc
      refine ⟨hrt, hpu.trans hpt, ?_⟩
      rw [hpu.eventDelta_append hpt, dataVATraceV3_append, du, dt]
      rfl
  | case2 b idx al out =>
    intro s hs hr
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right out] at hr
    obtain ⟨_, ht⟩ := pure_ok_elim hr
    rw [ht]
    exact ⟨hs, EventsPrefix.refl _, by simp [eventDelta, dataVATraceV3]⟩

/-- The loop's V3-empty trace gives no SVE data event. -/
theorem noSveData_of_traceV3_nil {s t : State} (h : dataVATraceV3 (eventDelta s t) = []) : NoSveData s t := by
  have hl := dataVATraceV3_length (eventDelta s t)
  rw [h] at hl
  have h2 : dataVATraceV2 (eventDelta s t) = [] := List.length_eq_zero_iff.mp (by simp at hl; omega)
  exact noSveData_of_traceEq (h.trans h2.symm)

end
end IsaWitness.Std.Leak
