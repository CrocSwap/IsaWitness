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

/-- `Loc.copy_frame` at `Loc.gpr` (D705 split). -/
theorem Loc.copy_frame_c00 (i : Fin 31) (l' : Loc) (h : (Loc.gpr i).overlaps l' = false) (src dst :
    Regs) :
    Agree [l'] dst ((Loc.gpr i).copy src dst) := by
  revert i
  intro _ h
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  cases m <;> frame_case

/-- `Loc.copy_frame` at `Loc.nzcv` (D705 split). -/
theorem Loc.copy_frame_c01 (l' : Loc) (h : Loc.nzcv.overlaps l' = false) (src dst : Regs) :
    Agree [l'] dst (Loc.nzcv.copy src dst) := by
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  cases m <;> frame_case

/-- `Loc.copy_frame` at `Loc.pstate` (D705 split). -/
theorem Loc.copy_frame_c02 (f : PField) (l' : Loc) (h : (Loc.pstate f).overlaps l' = false) (src dst
    : Regs) :
    Agree [l'] dst ((Loc.pstate f).copy src dst) := by
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  exact pstate_frame f m h src dst

/-- `Loc.copy_frame` at `Loc.z` (D705 split). -/
theorem Loc.copy_frame_c03 (i : Fin 32) (l' : Loc) (h : (Loc.z i).overlaps l' = false) (src dst :
    Regs) :
    Agree [l'] dst ((Loc.z i).copy src dst) := by
  revert i
  intro _ h
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  cases m <;> frame_case

/-- `Loc.copy_frame` at `Loc.vlow` (D705 split). -/
theorem Loc.copy_frame_c04 (i : Fin 32) (l' : Loc) (h : (Loc.vlow i).overlaps l' = false) (src dst :
    Regs) :
    Agree [l'] dst ((Loc.vlow i).copy src dst) := by
  revert i
  intro _ h
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  cases m <;> frame_case

/-- `Loc.copy_frame` at `Loc.p` (D705 split). -/
theorem Loc.copy_frame_c05 (i : Fin 16) (l' : Loc) (h : (Loc.p i).overlaps l' = false) (src dst :
    Regs) :
    Agree [l'] dst ((Loc.p i).copy src dst) := by
  revert i
  intro _ h
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  cases m <;> frame_case

/-- `Loc.copy_frame` at `Loc.field` (D705 split). -/
theorem Loc.copy_frame_c06 (f : RField) (l' : Loc) (h : (Loc.field f).overlaps l' = false) (src dst
    : Regs) :
    Agree [l'] dst ((Loc.field f).copy src dst) := by
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  exact field_frame f m h src dst

end IsaWitness.Std
