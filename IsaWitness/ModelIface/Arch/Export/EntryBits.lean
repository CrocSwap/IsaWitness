/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Run

/-!
# Bits of EDSCR and PMBLIMITR_EL1, and one random choice of the model

Small facts that need the model's own definitions. `Release` may not unfold these (check C9), so they stand here.
-/

@[expose] public section
namespace IsaWitness.ModelIface.EntryBits
open Sail ArmFull ArmFull.Functions IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- Setting `EDSCR.PipeAdv` (bit 25) keeps the bits below it. -/
theorem pipeAdv_low (v : BitVec 32) {i : Nat} (hi : i < 25) :
    (_update_EDSCR_Type_PipeAdv v 1#1).getLsbD i = v.getLsbD i := by
  have m : ∀ j : Fin 25, (4261412863#32).getLsbD j = true ∧ (33554432#32).getLsbD j = false := by
    decide
  obtain ⟨a, b⟩ := m ⟨i, hi⟩
  simp only at a b
  simp [_update_EDSCR_Type_PipeAdv, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', a, b]

/-- `edscrB` changes only bits 29 and 30 of EDSCR. Here for the bits below 25. -/
theorem edscrB_low (r : Regs) {i : Nat} (hi : i < 25) :
    (IsaWitness.Std.Exception.edscrB r).getLsbD i = (Register._EDSCR.get r).getLsbD i := by
  have m : ∀ j : Fin 25, (2684354559#32).getLsbD j = true := by decide
  have a := m ⟨i, hi⟩
  simp only at a
  have b : i < 29 := by omega
  simp [IsaWitness.Std.Exception.edscrB, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
    a, b]

/-- `PMBLIMITR_EL1.E` is bit 0. -/
theorem pmblimitr_E (w : BitVec 64) : _get_PMBLIMITR_EL1_Type_E w = w.extractLsb' 0 1 := rfl

/-- The model's free choice of one bit reads the choice state and changes nothing. -/
theorem undefinedBool_run (l : ChoiceLabel) (s : IsaWitness.Std.State) :
    undefined_bool_at l () s = .ok (oracleChoiceSource.chooseAt .bool l s.choiceState) s := rfl

end IsaWitness.ModelIface.EntryBits
