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

/-- `Loc.copy_frame` at `Loc.bBitVec_32` (D705 split). -/
theorem Loc.copy_frame_c07 (k : Bank_BitVec_32) (l' : Loc) (h : (Loc.bBitVec_32 k).overlaps l' =
    false) (src dst : Regs) :
    Agree [l'] dst ((Loc.bBitVec_32 k).copy src dst) := by
  revert k
  intro _ h
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  cases m <;> frame_case

/-- `Loc.copy_frame` at `Loc.bVector_BitVec_32_16` (D705 split). -/
theorem Loc.copy_frame_c08 (k : Bank_Vector_BitVec_32_16) (l' : Loc) (h : (Loc.bVector_BitVec_32_16
    k).overlaps l' = false) (src dst : Regs) :
    Agree [l'] dst ((Loc.bVector_BitVec_32_16 k).copy src dst) := by
  revert k
  intro _ h
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  cases m <;> frame_case

/-- `Loc.copy_frame` at `Loc.bVector_BitVec_32_4` (D705 split). -/
theorem Loc.copy_frame_c09 (k : Bank_Vector_BitVec_32_4) (l' : Loc) (h : (Loc.bVector_BitVec_32_4
    k).overlaps l' = false) (src dst : Regs) :
    Agree [l'] dst ((Loc.bVector_BitVec_32_4 k).copy src dst) := by
  revert k
  intro _ h
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  cases m <;> frame_case

/-- `Loc.copy_frame` at `Loc.bVector_BitVec_64_32` (D705 split). -/
theorem Loc.copy_frame_c10 (k : Bank_Vector_BitVec_64_32) (l' : Loc) (h : (Loc.bVector_BitVec_64_32
    k).overlaps l' = false) (src dst : Regs) :
    Agree [l'] dst ((Loc.bVector_BitVec_64_32 k).copy src dst) := by
  revert k
  intro _ h
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  cases m <;> frame_case

/-- `Loc.copy_frame` at `Loc.bBitVec_64` (D705 split). -/
theorem Loc.copy_frame_c11 (k : Bank_BitVec_64) (l' : Loc) (h : (Loc.bBitVec_64 k).overlaps l' =
    false) (src dst : Regs) :
    Agree [l'] dst ((Loc.bBitVec_64 k).copy src dst) := by
  revert k
  intro _ h
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  cases m <;> frame_case

/-- `Loc.copy_frame` at `Loc.bVector_BitVec_64_16` (D705 split). -/
theorem Loc.copy_frame_c12 (k : Bank_Vector_BitVec_64_16) (l' : Loc) (h : (Loc.bVector_BitVec_64_16
    k).overlaps l' = false) (src dst : Regs) :
    Agree [l'] dst ((Loc.bVector_BitVec_64_16 k).copy src dst) := by
  revert k
  intro _ h
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  cases m <;> frame_case

/-- `Loc.copy_frame` at `Loc.bVector_BitVec_64_4` (D705 split). -/
theorem Loc.copy_frame_c13 (k : Bank_Vector_BitVec_64_4) (l' : Loc) (h : (Loc.bVector_BitVec_64_4
    k).overlaps l' = false) (src dst : Regs) :
    Agree [l'] dst ((Loc.bVector_BitVec_64_4 k).copy src dst) := by
  revert k
  intro _ h
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  cases m <;> frame_case

end IsaWitness.Std
