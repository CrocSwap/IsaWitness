/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary

/-! # Setting a single bit is an inclusive OR with the same update on zero. -/

public section
namespace IsaWitness.ModelIface.Core
open IsaWitness.Std.Kit.BitFieldSummary

theorem update_one_or {w : Nat} (x : BitVec w) (n : Nat) :
    Sail.BitVec.update x n 1#1 = x ||| Sail.BitVec.update 0#w n 1#1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or]
  by_cases e : i = n
  · subst i
    simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', hi]
  · rw [getLsbD_update_other _ _ _ _ e, getLsbD_update_other _ _ _ _ e]
    simp

end IsaWitness.ModelIface.Core
