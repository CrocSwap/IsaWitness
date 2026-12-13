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

/-- `Loc.copy_frame` at `Loc.bVector_BitVec_32_31` (D705 split). -/
theorem Loc.copy_frame_c14 (k : Bank_Vector_BitVec_32_31) (l' : Loc) (h : (Loc.bVector_BitVec_32_31
    k).overlaps l' = false) (src dst : Regs) :
    Agree [l'] dst ((Loc.bVector_BitVec_32_31 k).copy src dst) := by
  revert k
  intro _ h
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  cases m <;> frame_case

/-- `Loc.copy_frame` at `Loc.bBool` (D705 split). -/
theorem Loc.copy_frame_c15 (k : Bank_Bool) (l' : Loc) (h : (Loc.bBool k).overlaps l' = false) (src
    dst : Regs) :
    Agree [l'] dst ((Loc.bBool k).copy src dst) := by
  revert k
  intro _ h
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  cases m <;> frame_case

/-- `Loc.copy_frame` at `Loc.bInt` (D705 split). -/
theorem Loc.copy_frame_c16 (k : Bank_Int) (l' : Loc) (h : (Loc.bInt k).overlaps l' = false) (src dst
    : Regs) :
    Agree [l'] dst ((Loc.bInt k).copy src dst) := by
  revert k
  intro _ h
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  cases m <;> frame_case

/-- `Loc.copy_frame` at `Loc.bBitVec_1` (D705 split). -/
theorem Loc.copy_frame_c17 (k : Bank_BitVec_1) (l' : Loc) (h : (Loc.bBitVec_1 k).overlaps l' =
    false) (src dst : Regs) :
    Agree [l'] dst ((Loc.bBitVec_1 k).copy src dst) := by
  revert k
  intro _ h
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  cases m <;> frame_case

/-- `Loc.copy_frame` at `Loc.bBitVec_56` (D705 split). -/
theorem Loc.copy_frame_c18 (k : Bank_BitVec_56) (l' : Loc) (h : (Loc.bBitVec_56 k).overlaps l' =
    false) (src dst : Regs) :
    Agree [l'] dst ((Loc.bBitVec_56 k).copy src dst) := by
  revert k
  intro _ h
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  cases m <;> frame_case

/-- `Loc.copy_frame` at `Loc.bBitVec_16` (D705 split). -/
theorem Loc.copy_frame_c19 (k : Bank_BitVec_16) (l' : Loc) (h : (Loc.bBitVec_16 k).overlaps l' =
    false) (src dst : Regs) :
    Agree [l'] dst ((Loc.bBitVec_16 k).copy src dst) := by
  revert k
  intro _ h
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  cases m <;> frame_case

/-- `Loc.copy_frame` at `Loc.bBitVec_4` (D705 split). -/
theorem Loc.copy_frame_c20 (k : Bank_BitVec_4) (l' : Loc) (h : (Loc.bBitVec_4 k).overlaps l' =
    false) (src dst : Regs) :
    Agree [l'] dst ((Loc.bBitVec_4 k).copy src dst) := by
  revert k
  intro _ h
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  cases m <;> frame_case

end IsaWitness.Std
