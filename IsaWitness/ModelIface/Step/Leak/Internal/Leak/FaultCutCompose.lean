/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.FaultCutDefs
public import IsaWitness.ModelIface.Step.Shims

/-! # The memory fault cut: composition (D369)

A completed cut followed by any cut is a cut of the concatenated access list: its prefix is the
    whole first list
plus the second cut's prefix, and its writes are the first writes then the second ones. The split
    pair (low half
done, high half aborted) and the call/program cuts compose this way. -/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate

namespace IsaWitness.Std.Leak
set_option autoImplicit false

public section

theorem runBytes_split {s m t : State} (h1 : EventsPrefix s m) (h2 : EventsPrefix m t) :
    runBytes s t = runBytes s m ++ runBytes m t := by
  simp only [runBytes, EventsPrefix.eventDelta_append h1 h2, dataVATraceV2_append, traceBytes,
    List.flatMap_append]

theorem accBytes_split (l1 l2 : List (Bool × BitVec 64 × Nat)) :
    accBytes (l1 ++ l2) = accBytes l1 ++ accBytes l2 := by
  simp only [accBytes, List.flatMap_append]

theorem writeVAs_split (a b : List VByte) : writeVAs (a ++ b) = writeVAs a ++ writeVAs b := by
  simp [writeVAs, List.filterMap_append]

theorem lastWrite_split (W1 W2 : List (BitVec 64 × BitVec 8)) (q : BitVec 64) :
    lastWrite (W1 ++ W2) q = (lastWrite W2 q).or (lastWrite W1 q) := by
  unfold lastWrite
  rw [List.reverse_append, List.find?_append]
  cases (W2.reverse.find? fun w => w.1 == q) <;> simp

/-- **Composition**: a completed cut then a cut. -/
theorem MemFaultCut.after_done {s t z : State} {L1 L2 : List (Bool × BitVec 64 × Nat)} {k : Nat}
    {W1 W2 : List (BitVec 64 × BitVec 8)} (h1 : MemDoneCut s t L1 W1)
        (h2 : MemFaultCut t z L2 k W2) :
    MemFaultCut s z (L1 ++ L2) ((accBytes L1).length + k) (W1 ++ W2) := by
  have take_eq : (accBytes (L1 ++ L2)).take ((accBytes L1).length + k) = accBytes L1 ++
      (accBytes L2).take k :=
    by
    rw [accBytes_split, List.take_append, List.take_of_length_le (by omega)]
    congr 2; omega
  refine ⟨h1.events.trans h2.events, ?_, ?_, ?_, ?_⟩
  · rw [accBytes_split, List.length_append]; have := h2.len; omega
  · intro b
    rw [take_eq, runBytes_split h1.events h2.events, List.mem_append, List.mem_append, h2.bytes b]
    have hb := h1.bytes b
    rw [List.take_of_length_le (Nat.le_refl _)] at hb
    rw [hb]
  · rw [take_eq, writeVAs_split, List.map_append, h2.order,
        ← List.take_of_length_le (l := accBytes L1) (Nat.le_refl _),
      ← h1.order]
  · intro q hq b hz
    rw [lastWrite_split]
    have f2 := h2.frame q hq b hz
    cases e2 : lastWrite W2 q with
    | some v => rw [e2] at f2; exact f2
    | none =>
      rw [e2] at f2
      simp only [Option.none_or]
      exact h1.frame q hq b f2

/-- A completed cut then a completed cut is a completed cut. -/
theorem MemDoneCut.trans {s t z : State} {L1 L2 : List (Bool × BitVec 64 × Nat)}
    {W1 W2 : List (BitVec 64 × BitVec 8)} (h1 : MemDoneCut s t L1 W1) (h2 : MemDoneCut t z L2 W2) :
    MemDoneCut s z (L1 ++ L2) (W1 ++ W2) := by
  have h := MemFaultCut.after_done h1 h2
  unfold MemDoneCut
  rw [accBytes_split, List.length_append]; exact h

/-- A completed cut then an abort is an abort. -/
theorem MemAbortCut.after_done {s t z : State} {L1 L2 : List (Bool × BitVec 64 × Nat)} {k : Nat}
    {W1 W2 : List (BitVec 64 × BitVec 8)} (h1 : MemDoneCut s t L1 W1)
        (h2 : MemAbortCut t z L2 k W2) :
    MemAbortCut s z (L1 ++ L2) ((accBytes L1).length + k) (W1 ++ W2) :=
  ⟨MemFaultCut.after_done h1 h2.1, by rw [accBytes_split, List.length_append]; have := h2.2; omega⟩

end

end IsaWitness.Std.Leak
