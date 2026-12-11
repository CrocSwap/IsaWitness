/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleBtiPure
public import IsaWitness.Std.Forms.AddressRelative.Bundle
public import IsaWitness.Std.Forms.VariableShift.Bundle
public import IsaWitness.Std.Forms.LeadingCount.Bundle
public import IsaWitness.Std.Forms.Extract.Bundle
public import IsaWitness.Std.Forms.MultiplySubLong.Bundle
public import IsaWitness.Std.Forms.Divide.Bundle
public import IsaWitness.Std.Forms.Reversal.Bundle
public import IsaWitness.Std.Forms.AddSubCarry.Bundle
public import IsaWitness.Std.Forms.MoveWide.Bundle

import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureProg
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleBtiPure

public section
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
set_option autoImplicit false

/-! ## 1. Family-level `PublicControlProg` lemmas -/

theorem extract_publicControlProg (x : Forms.Extract.Operands) :
    PublicControlProg (Forms.Extract.execProg x) := by
  unfold Forms.Extract.execProg
  split
  · exact PublicControlProg.raise
  · exact gprResult_prog_publicControlProg _ _ _

theorem reversal_byte_publicControlProg (x : Forms.Reversal.Byte.Operands) :
    PublicControlProg (Forms.Reversal.Byte.execProg x) := by
  unfold Forms.Reversal.Byte.execProg
  split
  · exact PublicControlProg.raise
  · exact gprResult_prog_publicControlProg _ _ _

theorem addSubCarry_publicControlProg (flags sub : Bool) (x : Forms.AddSubCarry.Operands) :
    PublicControlProg (Forms.AddSubCarry.execProg flags sub x) := by
  apply bumps_publicControlProg
  apply PublicControlProg.setRegs_footprint _ PublicControlProg.done
  intro l hl
  unfold Forms.AddSubCarry.footprint at hl
  by_cases hd : x.Rd.toNat < 31
  · cases flags <;> simp only [hd, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, List.nil_append,
      List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hl
    · subst hl; exact isUserContentFootprintLoc_gpr _
    · rcases hl with rfl | rfl
      · exact isUserContentFootprintLoc_nzcv
      · exact isUserContentFootprintLoc_gpr _
  · cases flags <;> simp only [hd, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true,
      List.mem_cons, List.not_mem_nil, or_false, List.append_nil] at hl
    · subst hl; exact isUserContentFootprintLoc_nzcv

theorem moveWide_publicControlProg (op : MoveWideOp) (x : Forms.MoveWide.Fields) :
    PublicControlProg (Forms.MoveWide.execProg op x) := by
  unfold Forms.MoveWide.execProg
  split
  · exact PublicControlProg.raise
  · apply PublicControlProg.bump
    apply PublicControlProg.setRegs_footprint _ PublicControlProg.done
    intro l hl
    unfold Forms.MoveWide.footprint at hl
    split at hl
    · simp only [List.mem_singleton] at hl
      subst hl; exact isUserContentFootprintLoc_gpr _
    · cases hl

end IsaWitness.Std.Leak
end
