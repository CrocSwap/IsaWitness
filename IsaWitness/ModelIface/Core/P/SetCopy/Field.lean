module
public import IsaWitness.ModelIface.Core.P.SetCopy.Field0
public import IsaWitness.ModelIface.Core.P.SetCopy.Field1
public section
/-! # IsaWitness.ModelIface.Core.P.SetCopy.Field (private)

`Loc.copy` commutation for every `RField` location (assembles Field0/Field1). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.ModelIface

namespace IsaWitness.ModelIface.Core.P

theorem copy_comm_field (f : RField) (l' : Loc) (x y d : Regs) (h : (Loc.field f).bit ≠ l'.bit) :
    (Loc.field f).copy x (l'.copy y d) = l'.copy y ((Loc.field f).copy x d) := by
  match f with
  | .«__emulator_termination_opcode» => exact copy_comm_field_0 l' x y d h
  | .PMEVCNTSVR_EL1 => exact copy_comm_field_1 l' x y d h
  | .SPESampleCounter => exact copy_comm_field_2 l' x y d h
  | .SPERecordData => exact copy_comm_field_3 l' x y d h
  | .SP_EL3 => exact copy_comm_field_4 l' x y d h
  | .SP_EL2 => exact copy_comm_field_5 l' x y d h
  | .SP_EL1 => exact copy_comm_field_6 l' x y d h
  | .SP_EL0 => exact copy_comm_field_7 l' x y d h
  | .«__mpam_vpmr_max» => exact copy_comm_field_8 l' x y d h
  | .«__BranchTaken» => exact copy_comm_field_9 l' x y d h
  | .Branchtypetaken => exact copy_comm_field_10 l' x y d h
  | .«__ThisInstrEnc» => exact copy_comm_field_11 l' x y d h
  | .«__SPE_LFSR» => exact copy_comm_field_12 l' x y d h
  | .SPESampleOpType => exact copy_comm_field_13 l' x y d h
  | .TSTATE => exact copy_comm_field_14 l' x y d h
  | .FPSR => exact copy_comm_field_15 l' x y d h
  | .FPCR => exact copy_comm_field_16 l' x y d h
  | .«_ZT0» => exact copy_comm_field_17 l' x y d h
  | .«_ZA» => exact copy_comm_field_18 l' x y d h
  | .«_FFR» => exact copy_comm_field_19 l' x y d h
  | .BTypeCompatible => exact copy_comm_field_20 l' x y d h
  | .BTypeNext => exact copy_comm_field_21 l' x y d h
  | .RC => exact copy_comm_field_22 l' x y d h
  | .PhysicalCount => exact copy_comm_field_23 l' x y d h
  | .«_PC» => exact copy_comm_field_24 l' x y d h
  | .ShouldAdvanceSS => exact copy_comm_field_25 l' x y d h
  | .ShouldAdvanceIT => exact copy_comm_field_26 l' x y d h
  | .PMULastThresholdValue => exact copy_comm_field_27 l' x y d h
  | .PMUEventAccumulator => exact copy_comm_field_28 l' x y d h
  | .VariantImplemented => exact copy_comm_field_29 l' x y d h
  | .FeatureImpl => exact copy_comm_field_30 l' x y d h

end IsaWitness.ModelIface.Core.P
