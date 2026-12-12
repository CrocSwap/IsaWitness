/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.TakenRegsFPDefs
public import IsaWitness.Std.Forms.ScalarFP.Effects.Defs
import IsaWitness.Std.Kit.Pilot.BitFieldSummary
import all IsaWitness.Std.Forms.ScalarFP.Exception.Defs

open Sail ArmFull IsaWitness.Std.UserView IsaWitness.Std.Forms.ScalarFP
open IsaWitness.Std.Kit.BitFieldSummary
namespace IsaWitness.Std.Cycle.Proof
public section

-- CORE: A single flag set is OR with the same update on zero.
theorem fpsrSets_bit (x : BitVec 64) (n : Nat) (h : fpsrCumulMask.getLsbD n = true) :
    FpsrSets x (Sail.BitVec.update x n 1#1) := by
  refine ⟨Sail.BitVec.update 0#64 n 1#1, ?_, ?_⟩
  · rw [masked_update _ _ _ _ h, BitVec.zero_and]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_or]
    by_cases e : i = n
    · subst i
      simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', BitVec.getLsbD_shiftLeft, hi]
    · rw [getLsbD_update_other _ _ _ _ e, getLsbD_update_other _ _ _ _ e]
      simp

theorem projRegsFP_setCumulative (s : State) (e : FPExc) :
    ProjRegsFP (projRegs s) (projRegs {s with regs := setCumulative e s.regs}) :=
  ⟨rfl, fpsrSets_bit s.regs.FPSR (cumulativeBit e) (by cases e <;> decide)⟩

theorem projRegsFP_setUfc (s : State) :
    ProjRegsFP (projRegs s) (projRegs {s with regs := setUfc s.regs}) :=
  ⟨rfl, fpsrSets_bit s.regs.FPSR 3 (by decide)⟩

end
end IsaWitness.Std.Cycle.Proof

