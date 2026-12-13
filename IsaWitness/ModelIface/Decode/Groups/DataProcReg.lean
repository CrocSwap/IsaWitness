/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.Groups.DataProcReg.Whole
public import IsaWitness.ModelIface.Decode.FallThrough

@[expose] public section

/-! Scratch (D776): DataProcReg as an ordered route catalog, and its fall-through. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting IsaWitness.ModelIface.Decode
set_option autoImplicit false
set_option maxRecDepth 8192

namespace IsaWitness.ModelIface.Decode.Groups.DataProcReg

noncomputable def blocks {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec
    32) : List (List Arm) :=
  [Whole.entries (real := real) pc word]

def catalog : List (List Route) := [Whole.routes]

theorem blocks_routes {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    (blocks (real := real) pc word).map (List.map Arm.route) = catalog := by
  rfl

/-- **DataProcReg fall-through.** Every route of the group rejects the word: terminal fallback. -/
theorem fallThrough {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) (s : State)
    (rejects : ∀ routes ∈ catalog, ∀ r ∈ routes, r.guard.test word = false) :
    (__DecodeA64_DataProcReg (real := real) pc word : SailM Unit) s = terminalFallback s := by
  rw [Whole.exactSegment, runTerminal_eq]
  refine FallThrough.runSegments_rejects _ word [Whole.entries (real := real) pc word] s ?_
  intro arms inside a member
  simp only [List.mem_singleton] at inside
  subst inside
  exact rejects _ (List.mem_singleton.2 rfl) a.route
    (by rw [← Whole.entries_routes (real := real) pc word]; exact List.mem_map.2 ⟨a, member, rfl⟩)

end IsaWitness.ModelIface.Decode.Groups.DataProcReg
