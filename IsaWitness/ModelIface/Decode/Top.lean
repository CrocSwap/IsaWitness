/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.Groups.Reserved
public import IsaWitness.ModelIface.Decode.Groups.DataProcImm
public import IsaWitness.ModelIface.Decode.Groups.BranchExcSys
public import IsaWitness.ModelIface.Decode.Groups.DataProcReg
public import IsaWitness.ModelIface.Decode.Groups.SVE
public import IsaWitness.ModelIface.Decode.Groups.SME
public import IsaWitness.ModelIface.Decode.LdstSegments

@[expose] public section

/-! Scratch (D776, S7c): the whole A64 decoder falls through to `terminalFallback` (end of decode,
    then
`Error_Undefined`) on a word that every route of its top-level group rejects. Groups in __DecodeA64
    order:
Reserved, SME, Unallocated1, SVE, Unallocated2, DataProcImm, BranchExcSys, LoadStore, DataProcReg,
    DataProcFPSIMD. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting IsaWitness.ModelIface.Decode
set_option autoImplicit false
set_option maxRecDepth 8192

namespace IsaWitness.ModelIface.Decode.FallThrough

/-- The routes of the top-level decoder group a word selects (the `__DecodeA64` if-chain). -/
def allRoutes (word : BitVec 32) : List (List Route) :=
  if ((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb word 31 31)) == (0#1 : (BitVec
      1))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb word 28
      25)) == (0x0#4 : (BitVec 4)))) : Bool) then Groups.Reserved.catalog
  else   if ((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb word 31
      31)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb word
      28 25)) == (0x0#4 : (BitVec 4)))) : Bool) then Groups.SME.catalog ++ [Groups.SME.S16.routes]
  else   if (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb word 28
      25)) == (0x1#4 : (BitVec 4))) : Bool) then []
  else   if (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb word 28
      25)) == (0x2#4 : (BitVec 4))) : Bool) then Groups.SVE.catalog ++ [Groups.SVE.S28.routes]
  else   if (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb word 28
      25)) == (0x3#4 : (BitVec 4))) : Bool) then []
  else   if (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb word 28
      26)) == (0b100#3 : (BitVec 3))) : Bool) then Groups.DataProcImm.catalog
  else   if (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb word 28
      26)) == (0b101#3 : (BitVec 3))) : Bool) then Groups.BranchExcSys.catalog
  else   if ((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb word 27
      27)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb word
      25 25)) == (0#1 : (BitVec 1)))) : Bool) then LdstSegments.catalog
  else   if (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb word 27
      25)) == (0b101#3 : (BitVec 3))) : Bool) then Groups.DataProcReg.catalog
  else SimdSegments.catalog

theorem ldstFallThrough (pc : Int) (word : BitVec 32) (s : State)
    (rejects : ∀ routes ∈ LdstSegments.catalog, ∀ r ∈ routes, r.guard.test word = false) :
    (__DecodeA64_LoadStore pc word : SailM Unit) s = terminalFallback s := by
  rw [LdstSegments.catalogModel]
  apply runSegments_rejects
  intro arms inside a member
  exact rejects _ (by
    rw [← LdstSegments.blocks_routes pc word]; exact List.mem_map.2 ⟨arms, inside, rfl⟩) a.route
    (List.mem_map.2 ⟨a, member, rfl⟩)

theorem simdGroupFallThrough {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32)
    (s : State) (rejects : ∀ routes ∈ SimdSegments.catalog, ∀ r ∈ routes, r.guard.test word =
        false) :
    (__DecodeA64_DataProcFPSIMD (real := real) pc word : SailM Unit) s = terminalFallback s := by
  rw [SimdSegments.catalogModel]
  apply runSegments_rejects
  intro arms inside a member
  exact rejects _ (by
    rw [← SimdSegments.blocks_routes (real :=
        real) pc word]; exact List.mem_map.2 ⟨arms, inside, rfl⟩)
    a.route (List.mem_map.2 ⟨a, member, rfl⟩)

/-- **Whole-decoder fall-through.** A word that every route of its top-level group rejects decodes
to the terminal fallback. -/
theorem decodeFallThrough {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) (s :
    State)
    (rejects : ∀ routes ∈ allRoutes word, ∀ r ∈ routes, r.guard.test word = false) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s = terminalFallback s := by
  unfold allRoutes at rejects
  unfold __DecodeA64
  try dsimp only
  repeat' (split <;> simp only [*, ↓reduceIte, Bool.false_eq_true] at rejects)
  all_goals first
    | exact Groups.Reserved.fallThrough (real := real) pc word s rejects
    | exact Groups.DataProcImm.fallThrough (real := real) pc word s rejects
    | exact Groups.BranchExcSys.fallThrough (real := real) pc word s rejects
    | exact Groups.DataProcReg.fallThrough (real := real) pc word s rejects
    | exact Groups.SVE.fallThrough (real := real) pc word s (fun r hr => rejects r
        (List.mem_append_left _ hr))
        (rejects _ (List.mem_append_right _ (List.mem_singleton_self _)))
    | exact Groups.SME.fallThrough (real := real) pc word s (fun r hr => rejects r
        (List.mem_append_left _ hr))
        (rejects _ (List.mem_append_right _ (List.mem_singleton_self _)))
    | exact ldstFallThrough pc word s rejects
    | exact simdGroupFallThrough pc word s rejects
    | rfl

end IsaWitness.ModelIface.Decode.FallThrough
