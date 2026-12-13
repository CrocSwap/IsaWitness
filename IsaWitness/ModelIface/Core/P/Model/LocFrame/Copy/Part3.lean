/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.LocFrame.Field
public import IsaWitness.ModelIface.Core.P.Model.LocFrame.PState

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace IsaWitness.Std

/-- `Loc.copy_frame` at `Loc.bBitVec_128` (D705 split). -/
theorem Loc.copy_frame_c21 (k : Bank_BitVec_128) (l' : Loc) (h : (Loc.bBitVec_128 k).overlaps l' =
    false) (src dst : Regs) :
    Agree [l'] dst ((Loc.bBitVec_128 k).copy src dst) := by
  revert k
  intro _ h
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  cases m <;> frame_case

/-- `Loc.copy_frame` at `Loc.bVector_Bool_32` (D705 split). -/
theorem Loc.copy_frame_c22 (k : Bank_Vector_Bool_32) (l' : Loc) (h : (Loc.bVector_Bool_32
    k).overlaps l' = false) (src dst : Regs) :
    Agree [l'] dst ((Loc.bVector_Bool_32 k).copy src dst) := by
  revert k
  intro _ h
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  cases m <;> frame_case

/-- `Loc.copy_frame` at `Loc.bVector_BitVec_64_64` (D705 split). -/
theorem Loc.copy_frame_c23 (k : Bank_Vector_BitVec_64_64) (l' : Loc) (h : (Loc.bVector_BitVec_64_64
    k).overlaps l' = false) (src dst : Regs) :
    Agree [l'] dst ((Loc.bVector_BitVec_64_64 k).copy src dst) := by
  revert k
  intro _ h
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  cases m <;> frame_case

/-- `Loc.copy_frame` at `Loc.bOption_InterruptID` (D705 split). -/
theorem Loc.copy_frame_c24 (k : Bank_Option_InterruptID) (l' : Loc) (h : (Loc.bOption_InterruptID
    k).overlaps l' = false) (src dst : Regs) :
    Agree [l'] dst ((Loc.bOption_InterruptID k).copy src dst) := by
  revert k
  intro _ h
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  cases m <;> frame_case

/-- `Loc.copy_frame` at `Loc.bBitVec_8` (D705 split). -/
theorem Loc.copy_frame_c25 (k : Bank_BitVec_8) (l' : Loc) (h : (Loc.bBitVec_8 k).overlaps l' =
    false) (src dst : Regs) :
    Agree [l'] dst ((Loc.bBitVec_8 k).copy src dst) := by
  revert k
  intro _ h
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  cases m <;> frame_case

/-- `Loc.copy_frame` at `Loc.bBitVec_2` (D705 split). -/
theorem Loc.copy_frame_c26 (k : Bank_BitVec_2) (l' : Loc) (h : (Loc.bBitVec_2 k).overlaps l' =
    false) (src dst : Regs) :
    Agree [l'] dst ((Loc.bBitVec_2 k).copy src dst) := by
  revert k
  intro _ h
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  cases m <;> frame_case

/-- `Loc.copy_frame` at `Loc.bVector_BitVec_64_7` (D705 split). -/
theorem Loc.copy_frame_c27 (k : Bank_Vector_BitVec_64_7) (l' : Loc) (h : (Loc.bVector_BitVec_64_7
    k).overlaps l' = false) (src dst : Regs) :
    Agree [l'] dst ((Loc.bVector_BitVec_64_7 k).copy src dst) := by
  revert k
  intro _ h
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  cases m <;> frame_case

/-- `Loc.copy_frame` at `Loc.bSignal` (D705 split). -/
theorem Loc.copy_frame_c28 (k : Bank_Signal) (l' : Loc) (h : (Loc.bSignal k).overlaps l' = false)
    (src dst : Regs) :
    Agree [l'] dst ((Loc.bSignal k).copy src dst) := by
  revert k
  intro _ h
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  cases m <;> frame_case

end IsaWitness.Std
