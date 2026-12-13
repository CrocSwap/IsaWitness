module
public import IsaWitness.ModelIface.Core.P.SetCopy.Base
public section
/-! # IsaWitness.ModelIface.Core.P.SetCopy.Vec (private)

`Loc.copy` commutation for `gpr`, `p` and `nzcv`. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.ModelIface
set_option maxHeartbeats 20000000

namespace IsaWitness.ModelIface.Core.P

theorem copy_comm_gpr (i : Fin 31) (l' : Loc) (x y d : Regs) (h : (Loc.gpr i).bit ≠ l'.bit) :
    (Loc.gpr i).copy x (l'.copy y d) = l'.copy y ((Loc.gpr i).copy x d) := by
  cases l' <;> (try rfl)
  case field g => cases g <;> rfl
  case gpr j =>
    simp only [Loc.bit] at h
    simp only [Loc.copy]; congr 1; ext q hq; simp only
        [Vector.getElem_set]; split <;> split <;> simp_all

theorem copy_comm_p (i : Fin 16) (l' : Loc) (x y d : Regs) (h : (Loc.p i).bit ≠ l'.bit) :
    (Loc.p i).copy x (l'.copy y d) = l'.copy y ((Loc.p i).copy x d) := by
  cases l' <;> (try rfl)
  case field g => cases g <;> rfl
  case p j =>
    simp only [Loc.bit] at h
    simp only [Loc.copy]; congr 1; ext q hq; simp only
        [Vector.getElem_set]; split <;> split <;> simp_all

theorem copy_comm_nzcv (l' : Loc) (x y d : Regs) (h : Loc.nzcv.bit ≠ l'.bit) :
    Loc.nzcv.copy x (l'.copy y d) = l'.copy y (Loc.nzcv.copy x d) := by
  cases l' <;> (try rfl)
  case field g => cases g <;> rfl
  case pstate f => simp only [Loc.copy]; congr 1; cases f <;> rfl
  case nzcv => exact absurd rfl h

end IsaWitness.ModelIface.Core.P
