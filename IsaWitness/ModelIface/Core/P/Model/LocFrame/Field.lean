/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.LocFrame.CaseTactic
public import IsaWitness.ModelIface.Core.P.Model.LocFrame.Field.Part0
public import IsaWitness.ModelIface.Core.P.Model.LocFrame.Field.Part1
public import IsaWitness.ModelIface.Core.P.Model.LocFrame.Field.Part2
public import IsaWitness.ModelIface.Core.P.Model.LocFrame.Field.Part3
public import IsaWitness.ModelIface.Core.P.Model.LocFrame.Field.Part4
public import IsaWitness.ModelIface.Core.P.Model.LocFrame.Field.Part5

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace IsaWitness.Std

theorem field_frame (f : RField) (m : Loc) (h : (Loc.field f).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.field f).copy src dst) = (Loc.field f).copy src dst := by
  cases f
  · exact field_frame_c00 m h src dst
  · exact field_frame_c01 m h src dst
  · exact field_frame_c02 m h src dst
  · exact field_frame_c03 m h src dst
  · exact field_frame_c04 m h src dst
  · exact field_frame_c05 m h src dst
  · exact field_frame_c06 m h src dst
  · exact field_frame_c07 m h src dst
  · exact field_frame_c08 m h src dst
  · exact field_frame_c09 m h src dst
  · exact field_frame_c10 m h src dst
  · exact field_frame_c11 m h src dst
  · exact field_frame_c12 m h src dst
  · exact field_frame_c13 m h src dst
  · exact field_frame_c14 m h src dst
  · exact field_frame_c15 m h src dst
  · exact field_frame_c16 m h src dst
  · exact field_frame_c17 m h src dst
  · exact field_frame_c18 m h src dst
  · exact field_frame_c19 m h src dst
  · exact field_frame_c20 m h src dst
  · exact field_frame_c21 m h src dst
  · exact field_frame_c22 m h src dst
  · exact field_frame_c23 m h src dst
  · exact field_frame_c24 m h src dst
  · exact field_frame_c25 m h src dst
  · exact field_frame_c26 m h src dst
  · exact field_frame_c27 m h src dst
  · exact field_frame_c28 m h src dst
  · exact field_frame_c29 m h src dst
  · exact field_frame_c30 m h src dst

end IsaWitness.Std
