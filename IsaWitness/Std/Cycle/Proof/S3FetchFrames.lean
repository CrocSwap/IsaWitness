/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Proof.S3Parts

/-! The fetch prelude's register writes stay inside `fetchEntryFp`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- The fetch prelude's writes (`BTypeCompatible`, `__InstructionStep`, optionally `InGuardedPage`) are framed by
`fetchEntryFp`. -/
theorem fetchEntryFp_restore_cut (r : Regs) :
    fetchEntryFp.restore r (Register.__InstructionStep.set false (Register.BTypeCompatible.set false r)) = r := by
  cases r
  simp only [Footprint.restore, fetchEntryFp, List.foldl, Loc.copy, Register.__InstructionStep,
    Register.BTypeCompatible, Regs.ref_Bool, Register.InGuardedPage]
  congr 1
  funext k
  simp only [RegMap.set]
  repeat' split
  all_goals simp_all

theorem fetchEntryFp_restore_igp (g : Bool) (r : Regs) :
    fetchEntryFp.restore r
      (Register.InGuardedPage.set g (Register.__InstructionStep.set false (Register.BTypeCompatible.set false r))) =
      r := by
  cases r
  simp only [Footprint.restore, fetchEntryFp, List.foldl, Loc.copy, Register.__InstructionStep,
    Register.BTypeCompatible, Regs.ref_Bool, Register.InGuardedPage]
  congr 1
  funext k
  simp only [RegMap.set]
  repeat' split
  all_goals simp_all


/-- The fetch view's byte order is `readWordLE`'s. -/
theorem bytes_word (b0 b1 b2 b3 : BitVec 8) :
    ((b3 ++ b2 ++ b1 ++ b0).cast (by decide) : BitVec 32) =
      b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8) ||| (b2.zeroExtend 32 <<< 16) ||| (b3.zeroExtend 32 <<< 24) := by
  ext i hi
  simp only [BitVec.getElem_cast, BitVec.getElem_append, BitVec.getElem_or, BitVec.getElem_shiftLeft,
    BitVec.getElem_setWidth, BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth]
  by_cases h8 : i < 8
  · simp [h8, show i < 16 from by omega, show i < 24 from by omega]
  · have g0 : b0.getLsbD i = false := BitVec.getLsbD_of_ge b0 i (by omega)
    have e16 : i - 8 - 8 = i - 16 := by omega
    have e24 : i - 8 - 8 - 8 = i - 24 := by omega
    by_cases h16 : i < 16
    · simp [h8, h16, g0, show i < 24 from by omega, show i - 8 < 8 from by omega]
    · have g1 : b1.getLsbD (i - 8) = false := BitVec.getLsbD_of_ge b1 (i - 8) (by omega)
      by_cases h24 : i < 24
      · simp [h8, h16, h24, g0, g1, e16, show i - 16 < 8 from by omega, show ¬ (i - 8 < 8) from by omega]
      · have g2 : b2.getLsbD (i - 16) = false := BitVec.getLsbD_of_ge b2 (i - 16) (by omega)
        have e24' : i - 16 - 8 = i - 24 := by omega
        simp [h8, h16, h24, g0, g1, g2, e16, e24, e24', show ¬ (i - 16 < 8) from by omega,
          show ¬ (i - 8 < 8) from by omega, BitVec.getLsbD_eq_getElem, show i - 24 < 8 from by omega]

end


end IsaWitness.Std.Cycle.Proof
