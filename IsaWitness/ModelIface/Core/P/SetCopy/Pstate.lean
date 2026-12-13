module
public import IsaWitness.ModelIface.Core.P.SetCopy.Base
public section
/-! # IsaWitness.ModelIface.Core.P.SetCopy.Pstate (private)

`Loc.copy` commutation for a PSTATE field against every other location. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.ModelIface
set_option maxHeartbeats 20000000

namespace IsaWitness.ModelIface.Core.P

theorem copy_comm_pstate (f : PField) (l' : Loc) (x y d : Regs) (h : (Loc.pstate f).bit ≠ l'.bit) :
    (Loc.pstate f).copy x (l'.copy y d) = l'.copy y ((Loc.pstate f).copy x d) := by
  cases l' <;> (try rfl)
  case field g => cases g <;> rfl
  case nzcv =>
    simp only [Loc.copy]; congr 1; cases f <;> rfl
  case pstate f' =>
    simp only [Loc.bit] at h
    simp only [Loc.copy]; congr 1
    cases f <;> cases f' <;> first | rfl | (exfalso; exact h rfl)

end IsaWitness.ModelIface.Core.P
