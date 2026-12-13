/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdSegments

/-! # Decode fall-through (D776,
    S7c): a word that every route of a segment rejects falls through it.
Generic over the route engine (`runSegment`,
    `runSegments`), then instantiated on the SIMD catalog. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false

namespace IsaWitness.ModelIface.Decode.FallThrough

public section

/-- A segment whose every guard rejects the word skips, leaving the state unchanged. -/
theorem runSegment_rejects (word : BitVec 32) (arms : List Arm) (s : State)
    (rejects : ∀ a ∈ arms, a.route.guard.test word = false) :
    runSegment word arms s = .ok true s := by
  rw [runSegment_select]
  have none : arms.find? (fun arm => arm.route.matches word (Register.SEE.get s.regs)) = none := by
    rw [List.find?_eq_none]
    intro a ha
    simp [Route.matches, rejects a ha]
  rw [none]

/-- Blocks whose every route rejects the word all skip: `runSegments` reaches its tail. -/
theorem runSegments_rejects (tail : SailM Unit) (word : BitVec 32) (blocks : List (List Arm))
    (s : State) (rejects : ∀ arms ∈ blocks, ∀ a ∈ arms, a.route.guard.test word = false) :
    runSegments tail (blocks.map (runSegment word)) s = tail s := by
  apply runSegments_skip
  intro segment member
  obtain ⟨arms, inside, rfl⟩ := List.mem_map.1 member
  exact runSegment_rejects word arms s (rejects arms inside)

/-- **SIMD fall-through.** A word in the SIMD group (`topMask`) that every route of the SIMD catalog
rejects runs the terminal fallback: end of decode, then `Error_Undefined`. -/
theorem simdFallThrough {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) (s : State)
    (top : word &&& topMask = topMask)
    (rejects : ∀ routes ∈ SimdSegments.catalog, ∀ r ∈ routes, r.guard.test word = false) :
    (__DecodeA64 (real := real) pc word) s = terminalFallback s := by
  rw [decodeTop pc word top, SimdSegments.catalogModel]
  apply runSegments_rejects
  intro arms inside a member
  have routes : arms.map Arm.route ∈ SimdSegments.catalog := by
    rw [← SimdSegments.blocks_routes (real := real) pc word]
    exact List.mem_map.2 ⟨arms, inside, rfl⟩
  exact rejects _ routes a.route (List.mem_map.2 ⟨a, member, rfl⟩)

end

end IsaWitness.ModelIface.Decode.FallThrough
