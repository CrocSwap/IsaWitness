/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutReplay

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false
@[expose] public section

/-- The byte position fixes the number of writes, including duplicate addresses. -/
theorem MemFaultCut.take_writes {s t L n wr ws} (h : MemFaultCut s t L n wr)
    (hp : wr <+: ws) : ws.take (writeVAs ((accBytes L).take n)).length = wr := by
  obtain ⟨tail, rfl⟩ := hp
  rw [← h.order, List.length_map, List.take_left]

theorem CutCoupled.done {H : Handler} {A : AccFnR} {W : WriteFnR} {p : Prog} {s f t : State}
    (h : CutCoupled H A W p s f) (hr : Prog.runWith (fun c => c.run) p s = .ok () t) :
    MemDoneCut s t (accLogR H A p f) (writeLogR H W p f) := by
  have hc := h.ordered
  rw [hr] at hc
  exact hc

theorem CutCoupled.abort {H : Handler} {A : AccFnR} {W : WriteFnR} {p : Prog} {s f t : State}
    (h : CutCoupled H A W p s f)
    (hr : Prog.runWith (fun c => c.run) p s = .error (.User (.Error_ExceptionTaken ())) t) :
    ∃ n, MemAbortCut s t (accLogR H A p f) n
      ((writeLogR H W p f).take (writeVAs ((accBytes (accLogR H A p f)).take n)).length) := by
  have hc := h.ordered
  rw [hr] at hc
  obtain ⟨-, n, wr, ha, hp⟩ := hc
  exact ⟨n, by rw [ha.1.take_writes hp]; exact ha⟩

/-- One position controls observed bytes and the memory seen at entry. The flat
post-state must reflect each write to the queried address; no read proviso is used. -/
theorem CutCoupled.abort_prefix {H : Handler} {A : AccFnR} {W : WriteFnR} {p : Prog} {s f t : State}
    (h : CutCoupled H A W p s f)
    (hr : Prog.runWith (fun c => c.run) p s = .error (.User (.Error_ExceptionTaken ())) t)
    (old new : BitVec 64 → BitVec 8) :
    let L := accLogR H A p f
    ∃ n, n < (flatAccessBytes L).length ∧ EventsPrefix s t ∧
      (∀ b, b ∈ runBytes s t ↔ b ∈ (accBytes L).take n) ∧
      ∀ q : BitVec 64, q.toNat < 2 ^ 55 →
        (∀ b, Translate.el0ReadByte? s q = some b → old q = b) →
        (∀ b, (q,b) ∈ writeLogR H W p f → new q = b) →
        ∀ b, Translate.el0ReadByte? t q = some b →
          (if (true, q) ∈ (flatAccessBytes L).take n then new q else old q) = b := by
  obtain ⟨n, hc, hl⟩ := h.abort hr
  rw [accBytes_flat, List.length_map] at hl
  refine ⟨n, hl, hc.events, hc.bytes, ?_⟩
  intro q hq ha hw b hb
  exact hc.prefix_agrees old new q hq ha
    (fun v hv => hw v (List.mem_of_mem_take (lastWrite_mem hv))) hb

end
end IsaWitness.Std.Leak
