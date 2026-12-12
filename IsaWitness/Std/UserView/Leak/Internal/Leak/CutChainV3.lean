/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CutComposeV3

/-! # D369/A46: chains of completed cuts, then an abort

Segments are indexed by `i < k`: states `st i`, access lists `Ls i`, writes `Ws i`. Assume:
- each segment is a completed V3 cut `st i → st (i+1)`
- a final strict V3 cut `st k → t` follows

Then (`cutChainV3_abort`) the whole run `st 0 → t` is one V3 cut of the concatenated accesses, at the summed byte
count, with the concatenated writes, still strict. Its bytes are given in both the V3 and the V2 data trace.
`cutChainV3_done` is the same for a chain of completed cuts alone. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false

private theorem v2nil : dataVATraceV2 [] = [] := by
  have h := congrArg List.length (dataVATraceV2_append [] [])
  simp only [List.nil_append, List.length_append] at h
  exact List.length_eq_zero_iff.mp (by omega)

private theorem v3nil : dataVATraceV3 [] = [] := by
  have h := congrArg List.length (dataVATraceV3_append [] [])
  simp only [List.nil_append, List.length_append] at h
  exact List.length_eq_zero_iff.mp (by omega)

public section

/-- **Completed chain, V3.** -/
theorem cutChainV3_done : ∀ (k : Nat) (st : Nat → State) (Ls : Nat → List (Bool × BitVec 64 × Nat))
    (Ws : Nat → List (BitVec 64 × BitVec 8)),
    (∀ i < k, MemFaultCutV3 (st i) (st (i + 1)) (Ls i) (accBytes (Ls i)).length (Ws i)) →
    MemFaultCutV3 (st 0) (st k) ((List.range k).flatMap Ls)
      (accBytes ((List.range k).flatMap Ls)).length ((List.range k).flatMap Ws)
  | 0, st, Ls, Ws, _ => by
    simp only [List.range_zero, List.flatMap_nil]
    refine ⟨⟨EventsPrefix.refl _, by simp [accBytes], fun b => ?_, by simp [accBytes, writeVAs], ?_⟩, fun b => ?_⟩
    · simp [runBytes, eventDelta, traceBytes, accBytes, v2nil]
    · intro q _ b hb; simpa [lastWrite] using hb
    · simp [runBytesV3, eventDelta, traceBytes, accBytes, v3nil]
  | k + 1, st, Ls, Ws, h => by
    have ih := cutChainV3_done k (fun i => st (i + 1)) (fun i => Ls (i + 1)) (fun i => Ws (i + 1))
      (fun i hi => h (i + 1) (by omega))
    have c := (h 0 (by omega)).after_done ih
    simp only [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    rw [accBytes_split, List.length_append]
    exact c

/-- **Completed chain then a strict abort, V3 and V2.** -/
theorem cutChainV3_abort : ∀ (k : Nat) (st : Nat → State) (Ls : Nat → List (Bool × BitVec 64 × Nat))
    (Ws : Nat → List (BitVec 64 × BitVec 8)) {t : State} {K : List (Bool × BitVec 64 × Nat)} {n : Nat}
    {V : List (BitVec 64 × BitVec 8)},
    (∀ i < k, MemFaultCutV3 (st i) (st (i + 1)) (Ls i) (accBytes (Ls i)).length (Ws i)) →
    MemFaultCutV3 (st k) t K n V → n < (accBytes K).length →
    let P := (List.range k).flatMap Ls
    MemFaultCutV3 (st 0) t (P ++ K) ((accBytes P).length + n) ((List.range k).flatMap Ws ++ V) ∧
      (accBytes P).length + n < (accBytes (P ++ K)).length ∧
      (∀ b, b ∈ runBytesV3 (st 0) t ↔ b ∈ (accBytes (P ++ K)).take ((accBytes P).length + n)) ∧
      (∀ b, b ∈ runBytes (st 0) t ↔ b ∈ (accBytes (P ++ K)).take ((accBytes P).length + n)) := by
  intro k st Ls Ws t K n V hd ha lt P
  have c := (cutChainV3_done k st Ls Ws hd).after_done ha
  refine ⟨c, ?_, c.2, c.1.bytes⟩
  rw [accBytes_split, List.length_append]
  omega

end
end IsaWitness.Std.Leak
