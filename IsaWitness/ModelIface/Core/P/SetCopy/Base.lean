module
public import IsaWitness.ModelIface.Core.Interface.Laws
public section
/-! # IsaWitness.ModelIface.Core.P.SetCopy.Base (private)

Generic `RegMap` and `Loc.copy` facts: `copy_self`, set/set commutation. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.ModelIface
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000

namespace IsaWitness.ModelIface.Core.P

theorem regmap_set_self {κ α : Type} [DecidableEq κ] (f : RegMap κ α) (k : κ) :
    RegMap.set f k (f k) = f := by
  funext y; simp only [RegMap.set]; split <;> simp_all

theorem regmap_set_comm {κ α : Type} [DecidableEq κ] (f : RegMap κ α) {k k' : κ} (v w : α)
    (h : k ≠ k') : RegMap.set (RegMap.set f k' w) k v = RegMap.set (RegMap.set f k v) k' w := by
  funext y; simp only [RegMap.set]; split <;> split <;> simp_all

theorem pfield_set_get (f : PField) (p : ProcState) : f.set (f.get p) p = p := by
  cases f <;> rfl

/-- Copying a location from a state onto itself is the identity. -/
theorem copy_self (l : Loc) (x : Regs) : l.copy x x = x := by
  cases l
  case nzcv => rfl
  case field f => cases f <;> rfl
  case pstate f => simp only [Loc.copy, pfield_set_get]
  case gpr i =>
    simp only [Loc.copy]; congr 1; ext j hj; simp only [Vector.getElem_set]; split <;> simp_all
  case z i =>
    simp only [Loc.copy]; congr 1; ext j hj; simp only [Vector.getElem_set]; split <;> simp_all
  case p i =>
    simp only [Loc.copy]; congr 1; ext j hj; simp only [Vector.getElem_set]; split <;> simp_all
  case vlow i =>
    simp only [Loc.copy]; congr 1; ext j hj; simp only [Vector.getElem_set]; split
    · subst_vars; simp [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not,
        ← Bool.and_or_distrib_left]
    · rfl
  all_goals (simp only [Loc.copy, regmap_set_self])

end IsaWitness.ModelIface.Core.P
