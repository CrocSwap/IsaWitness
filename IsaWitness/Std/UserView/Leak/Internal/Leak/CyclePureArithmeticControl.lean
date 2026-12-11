/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleBtiPure
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleBtiPure
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureProg
public import IsaWitness.Std.Forms.AddSubImm.Core
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Forms.AddSubExtend.Core
public import IsaWitness.Std.Forms.LogicalImm.Core
public import IsaWitness.Std.Forms.LogicalShift.Core

public section
open ArmFull IsaWitness.Std

namespace IsaWitness.Std.Leak
set_option autoImplicit false

private theorem prefixedFlagsFootprint {tail : Footprint} (flags : Bool)
    (rest : ∀ l ∈ tail, isUserContentFootprintLoc l = true) :
    ∀ l ∈ (if flags then [.nzcv] else []) ++ tail, isUserContentFootprintLoc l = true := by
  intro l found
  rcases List.mem_append.mp found with flag | dest
  · cases flags <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_nil_iff, List.mem_singleton] at flag
    subst l
    exact isUserContentFootprintLoc_nzcv
  · exact rest l dest

private theorem registerOrStackFootprint (dst : BitVec 5) (discard : Bool) :
    ∀ l ∈ (if h : dst.toNat < 31 then [.gpr ⟨dst.toNat, h⟩] else
      if discard then [] else [.field .SP_EL0]), isUserContentFootprintLoc l = true := by
  intro l found
  split at found
  · simp only [List.mem_singleton] at found
    subst l
    exact isUserContentFootprintLoc_gpr _
  · cases discard <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_nil_iff, List.mem_singleton] at found
    subst l
    exact isUserContentFootprintLoc_sp_el0

theorem addSubImm_publicControlProg (flags sub : Bool) (x : Forms.AddSubImm.Fields) :
    PublicControlProg (Forms.AddSubImm.execProg flags sub x) := by
  unfold Forms.AddSubImm.execProg
  apply PublicControlProg.bump
  apply PublicControlProg.bump
  apply PublicControlProg.bump
  apply PublicControlProg.setRegs_footprint _ PublicControlProg.done
  exact prefixedFlagsFootprint flags (registerOrStackFootprint x.Rd flags)

theorem addSubShift_publicControlProg (flags sub : Bool) (x : Forms.AddSubShift.Fields) :
    PublicControlProg (Forms.AddSubShift.execProg flags sub x) := by
  unfold Forms.AddSubShift.execProg
  split
  · exact PublicControlProg.raise
  · apply PublicControlProg.bump
    apply PublicControlProg.bump
    apply PublicControlProg.bump
    apply PublicControlProg.setRegs_footprint _ PublicControlProg.done
    exact prefixedFlagsFootprint flags (gprResult_footprint_userContent x.Rd)

theorem addSubExtend_publicControlProg (flags sub : Bool) (x : Forms.AddSubExtend.Operands) :
    PublicControlProg (Forms.AddSubExtend.execProg flags sub x) := by
  unfold Forms.AddSubExtend.execProg
  split
  · exact PublicControlProg.raise
  · apply bumps_publicControlProg
    apply PublicControlProg.setRegs_footprint _ PublicControlProg.done
    exact prefixedFlagsFootprint flags (registerOrStackFootprint x.Rd flags)

theorem logicalShift_publicControlProg (op : LogicalOp) (invert flags : Bool) (x : Forms.LogicalShift.Operands) :
    PublicControlProg (Forms.LogicalShift.execProg op invert flags x) := by
  unfold Forms.LogicalShift.execProg
  split
  · exact PublicControlProg.raise
  · apply bumps_publicControlProg
    apply PublicControlProg.setRegs_footprint _ PublicControlProg.done
    exact prefixedFlagsFootprint flags (gprResult_footprint_userContent x.Rd)

theorem logicalImm_publicControlProg (op : LogicalOp) (flags : Bool) (x : Forms.MaskImmediate.Fields) :
    PublicControlProg (Forms.LogicalImm.execProg op flags x) := by
  unfold Forms.LogicalImm.execProg
  split
  · exact PublicControlProg.raise
  · split
    · exact PublicControlProg.raise
    · apply PublicControlProg.bump
      apply PublicControlProg.setRegs_footprint _ PublicControlProg.done
      exact prefixedFlagsFootprint flags (registerOrStackFootprint x.Rd flags)

end IsaWitness.Std.Leak
end
