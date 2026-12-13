module
public import IsaWitness.ModelIface.Core.P.SetCopy.Base
public section
/-! # IsaWitness.ModelIface.Core.P.SetCopy.Field0 (private)

`Loc.copy` commutation for the first half of the `RField` locations. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.ModelIface
set_option maxHeartbeats 20000000

namespace IsaWitness.ModelIface.Core.P

theorem copy_comm_field_0 (l' : Loc) (x y d : Regs) (h :
    (Loc.field .«__emulator_termination_opcode»).bit ≠ l'.bit) :
    (Loc.field .«__emulator_termination_opcode»).copy x (l'.copy y d) = l'.copy y
        ((Loc.field .«__emulator_termination_opcode»).copy x d) := by
  cases l' <;> (try rfl)
  case field g => cases g <;> first | rfl | (exfalso; exact h rfl)

theorem copy_comm_field_1 (l' : Loc) (x y d : Regs) (h : (Loc.field .PMEVCNTSVR_EL1).bit ≠ l'.bit) :
    (Loc.field .PMEVCNTSVR_EL1).copy x (l'.copy y d) = l'.copy y
        ((Loc.field .PMEVCNTSVR_EL1).copy x d) := by
  cases l' <;> (try rfl)
  case field g => cases g <;> first | rfl | (exfalso; exact h rfl)

theorem copy_comm_field_2 (l' : Loc) (x y d : Regs) (h :
    (Loc.field .SPESampleCounter).bit ≠ l'.bit) :
    (Loc.field .SPESampleCounter).copy x (l'.copy y d) = l'.copy y
        ((Loc.field .SPESampleCounter).copy x d) := by
  cases l' <;> (try rfl)
  case field g => cases g <;> first | rfl | (exfalso; exact h rfl)

theorem copy_comm_field_3 (l' : Loc) (x y d : Regs) (h : (Loc.field .SPERecordData).bit ≠ l'.bit) :
    (Loc.field .SPERecordData).copy x (l'.copy y d) = l'.copy y
        ((Loc.field .SPERecordData).copy x d) := by
  cases l' <;> (try rfl)
  case field g => cases g <;> first | rfl | (exfalso; exact h rfl)

theorem copy_comm_field_4 (l' : Loc) (x y d : Regs) (h : (Loc.field .SP_EL3).bit ≠ l'.bit) :
    (Loc.field .SP_EL3).copy x (l'.copy y d) = l'.copy y ((Loc.field .SP_EL3).copy x d) := by
  cases l' <;> (try rfl)
  case field g => cases g <;> first | rfl | (exfalso; exact h rfl)

theorem copy_comm_field_5 (l' : Loc) (x y d : Regs) (h : (Loc.field .SP_EL2).bit ≠ l'.bit) :
    (Loc.field .SP_EL2).copy x (l'.copy y d) = l'.copy y ((Loc.field .SP_EL2).copy x d) := by
  cases l' <;> (try rfl)
  case field g => cases g <;> first | rfl | (exfalso; exact h rfl)

theorem copy_comm_field_6 (l' : Loc) (x y d : Regs) (h : (Loc.field .SP_EL1).bit ≠ l'.bit) :
    (Loc.field .SP_EL1).copy x (l'.copy y d) = l'.copy y ((Loc.field .SP_EL1).copy x d) := by
  cases l' <;> (try rfl)
  case field g => cases g <;> first | rfl | (exfalso; exact h rfl)

theorem copy_comm_field_7 (l' : Loc) (x y d : Regs) (h : (Loc.field .SP_EL0).bit ≠ l'.bit) :
    (Loc.field .SP_EL0).copy x (l'.copy y d) = l'.copy y ((Loc.field .SP_EL0).copy x d) := by
  cases l' <;> (try rfl)
  case field g => cases g <;> first | rfl | (exfalso; exact h rfl)

theorem copy_comm_field_8 (l' : Loc) (x y d : Regs) (h :
    (Loc.field .«__mpam_vpmr_max»).bit ≠ l'.bit) :
    (Loc.field .«__mpam_vpmr_max»).copy x (l'.copy y d) = l'.copy y
        ((Loc.field .«__mpam_vpmr_max»).copy x d) := by
  cases l' <;> (try rfl)
  case field g => cases g <;> first | rfl | (exfalso; exact h rfl)

theorem copy_comm_field_9 (l' : Loc) (x y d : Regs) (h :
    (Loc.field .«__BranchTaken»).bit ≠ l'.bit) :
    (Loc.field .«__BranchTaken»).copy x (l'.copy y d) = l'.copy y
        ((Loc.field .«__BranchTaken»).copy x d) := by
  cases l' <;> (try rfl)
  case field g => cases g <;> first | rfl | (exfalso; exact h rfl)

theorem copy_comm_field_10 (l' : Loc) (x y d : Regs) (h :
    (Loc.field .Branchtypetaken).bit ≠ l'.bit) :
    (Loc.field .Branchtypetaken).copy x (l'.copy y d) = l'.copy y
        ((Loc.field .Branchtypetaken).copy x d) := by
  cases l' <;> (try rfl)
  case field g => cases g <;> first | rfl | (exfalso; exact h rfl)

theorem copy_comm_field_11 (l' : Loc) (x y d : Regs) (h :
    (Loc.field .«__ThisInstrEnc»).bit ≠ l'.bit) :
    (Loc.field .«__ThisInstrEnc»).copy x (l'.copy y d) = l'.copy y
        ((Loc.field .«__ThisInstrEnc»).copy x d) := by
  cases l' <;> (try rfl)
  case field g => cases g <;> first | rfl | (exfalso; exact h rfl)

theorem copy_comm_field_12 (l' : Loc) (x y d : Regs) (h : (Loc.field .«__SPE_LFSR»).bit ≠ l'.bit) :
    (Loc.field .«__SPE_LFSR»).copy x (l'.copy y d) = l'.copy y
        ((Loc.field .«__SPE_LFSR»).copy x d) := by
  cases l' <;> (try rfl)
  case field g => cases g <;> first | rfl | (exfalso; exact h rfl)

theorem copy_comm_field_13 (l' : Loc) (x y d : Regs) (h :
    (Loc.field .SPESampleOpType).bit ≠ l'.bit) :
    (Loc.field .SPESampleOpType).copy x (l'.copy y d) = l'.copy y
        ((Loc.field .SPESampleOpType).copy x d) := by
  cases l' <;> (try rfl)
  case field g => cases g <;> first | rfl | (exfalso; exact h rfl)

theorem copy_comm_field_14 (l' : Loc) (x y d : Regs) (h : (Loc.field .TSTATE).bit ≠ l'.bit) :
    (Loc.field .TSTATE).copy x (l'.copy y d) = l'.copy y ((Loc.field .TSTATE).copy x d) := by
  cases l' <;> (try rfl)
  case field g => cases g <;> first | rfl | (exfalso; exact h rfl)

end IsaWitness.ModelIface.Core.P
