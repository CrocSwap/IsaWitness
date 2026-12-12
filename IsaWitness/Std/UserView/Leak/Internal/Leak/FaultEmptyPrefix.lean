/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutV3Defs

/-! # D369/A25: the zero-length cut

A cut that performed none of its bytes (as at a fault on the first walk of a mapped demand access) has:
- an empty write log, so no stale write in the prefix (`MemFaultCut.zero_writes`)
- no data bytes in the run, V2 (`MemFaultCut.zero_runBytes`) or V3 (`MemFaultCutV3.zero_runBytesV3`)
- an event-log prefix and the memory frame: every EL0-readable byte at `t` (below `2^55`) was already readable
  with that value at `s` (`MemFaultCut.zero_frame`)

`MemFaultCutV3.zero_cut` collects these. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false

public section

variable {s t : State} {L : List (Bool × BitVec 64 × Nat)} {W : List (BitVec 64 × BitVec 8)}

theorem MemFaultCut.zero_writes (h : MemFaultCut s t L 0 W) : W = [] := by
  have o := h.order
  simp only [List.take_zero] at o
  have : (W.map fun w => some w.1.toNat).length = 0 := by rw [o]; rfl
  simpa using this

theorem MemFaultCut.zero_runBytes (h : MemFaultCut s t L 0 W) : runBytes s t = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro b hb
  have := (h.bytes b).1 hb
  simp at this

theorem MemFaultCutV3.zero_runBytesV3 (h : MemFaultCutV3 s t L 0 W) : runBytesV3 s t = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro b hb
  have := (h.2 b).1 hb
  simp at this

theorem MemFaultCut.zero_frame (h : MemFaultCut s t L 0 W) (q : BitVec 64) (hq : q.toNat < 2 ^ 55) (b : BitVec 8)
    (hb : Translate.el0ReadByte? t q = some b) : Translate.el0ReadByte? s q = some b := by
  have f := h.frame q hq b hb
  rw [h.zero_writes] at f
  simpa [lastWrite] using f

/-- **The zero-length V3 cut**: event prefix, no writes, no V2 or V3 data bytes, and the EL0 memory frame. -/
theorem MemFaultCutV3.zero_cut (h : MemFaultCutV3 s t L 0 W) :
    EventsPrefix s t ∧ W = [] ∧ runBytes s t = [] ∧ runBytesV3 s t = [] ∧
      ∀ q : BitVec 64, q.toNat < 2 ^ 55 → ∀ b,
        Translate.el0ReadByte? t q = some b → Translate.el0ReadByte? s q = some b :=
  ⟨h.1.events, h.1.zero_writes, h.1.zero_runBytes, h.zero_runBytesV3, h.1.zero_frame⟩

end
end IsaWitness.Std.Leak
