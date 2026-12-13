module
public import IsaWitness.ModelIface.Core.P.SetCopy.Base
public section
/-! # IsaWitness.ModelIface.Core.P.SetCopy.Z (private)

`Loc.copy` commutation for `z` and `vlow` (they share a bit). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.ModelIface
set_option maxHeartbeats 20000000

namespace IsaWitness.ModelIface.Core.P

theorem copy_comm_z (i : Fin 32) (l' : Loc) (x y d : Regs) (h : (Loc.z i).bit ≠ l'.bit) :
    (Loc.z i).copy x (l'.copy y d) = l'.copy y ((Loc.z i).copy x d) := by
  cases l' <;> (try rfl)
  case field g => cases g <;> rfl
  all_goals (simp only [Loc.bit] at h; simp only [Loc.copy]; congr 1; ext q hq : 1; simp only
      [Vector.getElem_set]; split <;> split <;> simp_all)

theorem copy_comm_vlow (i : Fin 32) (l' : Loc) (x y d : Regs) (h : (Loc.vlow i).bit ≠ l'.bit) :
    (Loc.vlow i).copy x (l'.copy y d) = l'.copy y ((Loc.vlow i).copy x d) := by
  cases l' <;> (try rfl)
  case field g => cases g <;> rfl
  all_goals (simp only [Loc.bit] at h; simp only [Loc.copy]; congr 1; ext q hq : 1; simp only
      [Vector.getElem_set]; split <;> split <;> simp_all)

end IsaWitness.ModelIface.Core.P
