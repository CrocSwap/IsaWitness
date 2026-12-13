/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.LocFrame.Field
public import IsaWitness.ModelIface.Core.P.Model.LocFrame.PState
public import IsaWitness.ModelIface.Core.P.Model.LocFrame.Copy.Part0
public import IsaWitness.ModelIface.Core.P.Model.LocFrame.Copy.Part1
public import IsaWitness.ModelIface.Core.P.Model.LocFrame.Copy.Part2
public import IsaWitness.ModelIface.Core.P.Model.LocFrame.Copy.Part3

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace IsaWitness.Std

/-- Copying `l` from any source leaves every location that `l` does not overlap as it was. -/
theorem Loc.copy_frame (l l' : Loc) (h : l.overlaps l' = false) (src dst : Regs) :
    Agree [l'] dst (l.copy src dst) := by
  cases l
  · exact Loc.copy_frame_c00 _ l' h src dst
  · exact Loc.copy_frame_c01 l' h src dst
  · exact Loc.copy_frame_c02 _ l' h src dst
  · exact Loc.copy_frame_c03 _ l' h src dst
  · exact Loc.copy_frame_c04 _ l' h src dst
  · exact Loc.copy_frame_c05 _ l' h src dst
  · exact Loc.copy_frame_c06 _ l' h src dst
  · exact Loc.copy_frame_c07 _ l' h src dst
  · exact Loc.copy_frame_c08 _ l' h src dst
  · exact Loc.copy_frame_c09 _ l' h src dst
  · exact Loc.copy_frame_c10 _ l' h src dst
  · exact Loc.copy_frame_c11 _ l' h src dst
  · exact Loc.copy_frame_c12 _ l' h src dst
  · exact Loc.copy_frame_c13 _ l' h src dst
  · exact Loc.copy_frame_c14 _ l' h src dst
  · exact Loc.copy_frame_c15 _ l' h src dst
  · exact Loc.copy_frame_c16 _ l' h src dst
  · exact Loc.copy_frame_c17 _ l' h src dst
  · exact Loc.copy_frame_c18 _ l' h src dst
  · exact Loc.copy_frame_c19 _ l' h src dst
  · exact Loc.copy_frame_c20 _ l' h src dst
  · exact Loc.copy_frame_c21 _ l' h src dst
  · exact Loc.copy_frame_c22 _ l' h src dst
  · exact Loc.copy_frame_c23 _ l' h src dst
  · exact Loc.copy_frame_c24 _ l' h src dst
  · exact Loc.copy_frame_c25 _ l' h src dst
  · exact Loc.copy_frame_c26 _ l' h src dst
  · exact Loc.copy_frame_c27 _ l' h src dst
  · exact Loc.copy_frame_c28 _ l' h src dst


end IsaWitness.Std
