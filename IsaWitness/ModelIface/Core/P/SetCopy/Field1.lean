module
public import IsaWitness.ModelIface.Core.P.SetCopy.Base
public section
/-! # IsaWitness.ModelIface.Core.P.SetCopy.Field1 (private)

`Loc.copy` commutation for the second half of the `RField` locations. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.ModelIface
set_option maxHeartbeats 20000000

namespace IsaWitness.ModelIface.Core.P

theorem copy_comm_field_15 (l' : Loc) (x y d : Regs) (h : (Loc.field .FPSR).bit ≠ l'.bit) :
    (Loc.field .FPSR).copy x (l'.copy y d) = l'.copy y ((Loc.field .FPSR).copy x d) := by
  cases l' <;> (try rfl)
  case field g => cases g <;> first | rfl | (exfalso; exact h rfl)

theorem copy_comm_field_16 (l' : Loc) (x y d : Regs) (h : (Loc.field .FPCR).bit ≠ l'.bit) :
    (Loc.field .FPCR).copy x (l'.copy y d) = l'.copy y ((Loc.field .FPCR).copy x d) := by
  cases l' <;> (try rfl)
  case field g => cases g <;> first | rfl | (exfalso; exact h rfl)

theorem copy_comm_field_17 (l' : Loc) (x y d : Regs) (h : (Loc.field .«_ZT0»).bit ≠ l'.bit) :
    (Loc.field .«_ZT0»).copy x (l'.copy y d) = l'.copy y ((Loc.field .«_ZT0»).copy x d) := by
  cases l' <;> (try rfl)
  case field g => cases g <;> first | rfl | (exfalso; exact h rfl)

theorem copy_comm_field_18 (l' : Loc) (x y d : Regs) (h : (Loc.field .«_ZA»).bit ≠ l'.bit) :
    (Loc.field .«_ZA»).copy x (l'.copy y d) = l'.copy y ((Loc.field .«_ZA»).copy x d) := by
  cases l' <;> (try rfl)
  case field g => cases g <;> first | rfl | (exfalso; exact h rfl)

theorem copy_comm_field_19 (l' : Loc) (x y d : Regs) (h : (Loc.field .«_FFR»).bit ≠ l'.bit) :
    (Loc.field .«_FFR»).copy x (l'.copy y d) = l'.copy y ((Loc.field .«_FFR»).copy x d) := by
  cases l' <;> (try rfl)
  case field g => cases g <;> first | rfl | (exfalso; exact h rfl)

theorem copy_comm_field_20 (l' : Loc) (x y d : Regs) (h :
    (Loc.field .BTypeCompatible).bit ≠ l'.bit) :
    (Loc.field .BTypeCompatible).copy x (l'.copy y d) = l'.copy y
        ((Loc.field .BTypeCompatible).copy x d) := by
  cases l' <;> (try rfl)
  case field g => cases g <;> first | rfl | (exfalso; exact h rfl)

theorem copy_comm_field_21 (l' : Loc) (x y d : Regs) (h : (Loc.field .BTypeNext).bit ≠ l'.bit) :
    (Loc.field .BTypeNext).copy x (l'.copy y d) = l'.copy y ((Loc.field .BTypeNext).copy x d) := by
  cases l' <;> (try rfl)
  case field g => cases g <;> first | rfl | (exfalso; exact h rfl)

theorem copy_comm_field_22 (l' : Loc) (x y d : Regs) (h : (Loc.field .RC).bit ≠ l'.bit) :
    (Loc.field .RC).copy x (l'.copy y d) = l'.copy y ((Loc.field .RC).copy x d) := by
  cases l' <;> (try rfl)
  case field g => cases g <;> first | rfl | (exfalso; exact h rfl)

theorem copy_comm_field_23 (l' : Loc) (x y d : Regs) (h : (Loc.field .PhysicalCount).bit ≠ l'.bit) :
    (Loc.field .PhysicalCount).copy x (l'.copy y d) = l'.copy y
        ((Loc.field .PhysicalCount).copy x d) := by
  cases l' <;> (try rfl)
  case field g => cases g <;> first | rfl | (exfalso; exact h rfl)

theorem copy_comm_field_24 (l' : Loc) (x y d : Regs) (h : (Loc.field .«_PC»).bit ≠ l'.bit) :
    (Loc.field .«_PC»).copy x (l'.copy y d) = l'.copy y ((Loc.field .«_PC»).copy x d) := by
  cases l' <;> (try rfl)
  case field g => cases g <;> first | rfl | (exfalso; exact h rfl)

theorem copy_comm_field_25 (l' : Loc) (x y d : Regs) (h :
    (Loc.field .ShouldAdvanceSS).bit ≠ l'.bit) :
    (Loc.field .ShouldAdvanceSS).copy x (l'.copy y d) = l'.copy y
        ((Loc.field .ShouldAdvanceSS).copy x d) := by
  cases l' <;> (try rfl)
  case field g => cases g <;> first | rfl | (exfalso; exact h rfl)

theorem copy_comm_field_26 (l' : Loc) (x y d : Regs) (h :
    (Loc.field .ShouldAdvanceIT).bit ≠ l'.bit) :
    (Loc.field .ShouldAdvanceIT).copy x (l'.copy y d) = l'.copy y
        ((Loc.field .ShouldAdvanceIT).copy x d) := by
  cases l' <;> (try rfl)
  case field g => cases g <;> first | rfl | (exfalso; exact h rfl)

theorem copy_comm_field_27 (l' : Loc) (x y d : Regs) (h :
    (Loc.field .PMULastThresholdValue).bit ≠ l'.bit) :
    (Loc.field .PMULastThresholdValue).copy x (l'.copy y d) = l'.copy y
        ((Loc.field .PMULastThresholdValue).copy x d) := by
  cases l' <;> (try rfl)
  case field g => cases g <;> first | rfl | (exfalso; exact h rfl)

theorem copy_comm_field_28 (l' : Loc) (x y d : Regs) (h :
    (Loc.field .PMUEventAccumulator).bit ≠ l'.bit) :
    (Loc.field .PMUEventAccumulator).copy x (l'.copy y d) = l'.copy y
        ((Loc.field .PMUEventAccumulator).copy x d) := by
  cases l' <;> (try rfl)
  case field g => cases g <;> first | rfl | (exfalso; exact h rfl)

theorem copy_comm_field_29 (l' : Loc) (x y d : Regs) (h :
    (Loc.field .VariantImplemented).bit ≠ l'.bit) :
    (Loc.field .VariantImplemented).copy x (l'.copy y d) = l'.copy y
        ((Loc.field .VariantImplemented).copy x d) := by
  cases l' <;> (try rfl)
  case field g => cases g <;> first | rfl | (exfalso; exact h rfl)

theorem copy_comm_field_30 (l' : Loc) (x y d : Regs) (h : (Loc.field .FeatureImpl).bit ≠ l'.bit) :
    (Loc.field .FeatureImpl).copy x (l'.copy y d) = l'.copy y
        ((Loc.field .FeatureImpl).copy x d) := by
  cases l' <;> (try rfl)
  case field g => cases g <;> first | rfl | (exfalso; exact h rfl)

end IsaWitness.ModelIface.Core.P
