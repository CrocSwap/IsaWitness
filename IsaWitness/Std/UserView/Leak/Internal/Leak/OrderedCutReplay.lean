/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutWrites

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false
@[expose] public section

/-- Read the last committed value, or fall back to the original memory. -/
def replayWrites (old : BitVec 64 → BitVec 8) (wr : List (BitVec 64 × BitVec 8)) (q : BitVec 64) :=
  (lastWrite wr q).getD (old q)

/-- The final flat value is sound at written addresses exactly when the last
committed value there agrees with it. No condition is imposed on unwritten bytes. -/
theorem MemFaultCut.replay_iff {s t L n wr} (h : MemFaultCut s t L n wr)
    (old new : BitVec 64 → BitVec 8) (q : BitVec 64) :
    (replayWrites old wr q = if (true, q) ∈ (flatAccessBytes L).take n then new q else old q) ↔
      ∀ b, lastWrite wr q = some b → new q = b := by
  unfold replayWrites
  cases e : lastWrite wr q with
  | none =>
    have hn := mt (h.write_mem q).mp (lastWrite_none e)
    simp [hn]
  | some b =>
    have hy := (h.write_mem q).mpr ⟨b, lastWrite_mem e⟩
    simp [hy, eq_comm]

theorem MemFaultCut.replay {s t L n wr} (h : MemFaultCut s t L n wr)
    (old : BitVec 64 → BitVec 8) (q : BitVec 64) (hl : q.toNat < 2 ^ 55)
    (ha : ∀ b, Translate.el0ReadByte? s q = some b → old q = b)
    {b : BitVec 8} (hb : Translate.el0ReadByte? t q = some b) :
    replayWrites old wr q = b := by
  have frame := h.frame q hl b hb
  unfold replayWrites
  cases e : lastWrite wr q with
  | none => rw [e] at frame; exact ha _ frame
  | some v => rw [e] at frame; exact frame

theorem MemFaultCut.prefix_agrees {s t L n wr} (h : MemFaultCut s t L n wr)
    (old new : BitVec 64 → BitVec 8) (q : BitVec 64) (hl : q.toNat < 2 ^ 55)
    (ha : ∀ b, Translate.el0ReadByte? s q = some b → old q = b)
    (hw : ∀ b, lastWrite wr q = some b → new q = b)
    {b : BitVec 8} (hb : Translate.el0ReadByte? t q = some b) :
    (if (true, q) ∈ (flatAccessBytes L).take n then new q else old q) = b :=
  ((h.replay_iff old new q).mpr hw).symm.trans (h.replay old q hl ha hb)

/-- Two writes, no reads. The first byte alone cannot be reconstructed from the final byte. -/
theorem replay_repeat_control :
    let ws : List (BitVec 64 × BitVec 8) := [(0, 1), (0, 2)]
    let old : BitVec 64 → BitVec 8 := fun _ => 0
    replayWrites old (ws.take 1) 0 = 1 ∧ replayWrites old ws 0 = 2 ∧
      replayWrites old (ws.take 1) 0 ≠ replayWrites old ws 0 := by decide +kernel

end
end IsaWitness.Std.Leak
