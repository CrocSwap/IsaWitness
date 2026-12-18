/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.AluA
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.AluB
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.AluC
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Inv
public import IsaWitness.Release.Export.KitL1BitfieldVal
/-!
# `Release.TwoRun.CalleeSummary.DecRef.Val`: register values of the Local trace (D2309 C3)

The values the `AluA`/`AluB`/`AluC` words compute from a GPR file (`movX19Z_val`, `movX1_val`,
`movX0_val`, `movzW21_val`, `lsrX8_val`, `lsrX9_val`, `ubfxX10_val`), and the trajectory GPRs
they read (`Ent.gK_r : (e.gAt K)[r] = ...`, as `Alloc.GAt`).
-/
@[expose] public section
open IsaWitness.ModelIface.Model
namespace IsaWitness.Release.TwoRun.CalleeSummary.DecRef
open IsaWitness.Release.Export
open IsaWitness.Forms.Impl
set_option autoImplicit false

private theorem shl0 {w : Nat} (x : BitVec w) : x <<< (0 : Int) = x := by
  show BitVec.shiftLeft x 0 = x
  exact BitVec.shiftLeft_zero x

private theorem lsl0 : Forms.AddSubShift.decShift 0#2 = .ShiftType_LSL := rfl

/-- `bitfieldG` at a width `n = 64`, the masks cast to 64 bits. -/
theorem bitfieldG_64 {n : Nat} (x : Forms.MaskImmediate.Fields) (h : n = 64) (wm tm : BitVec n)
    (g : Vector (BitVec 64) 31) :
    KitL1.bitfieldG false true x wm tm g =
      BitVec.setWidth 64 (Forms.Bitfield.result false true (KitL1.operandG 64 x.Rd g)
        (KitL1.operandG 64 x.Rn g) x.immr.toNat x.imms.toNat (h ▸ wm) (h ▸ tm)) := by
  subst h
  rfl

theorem operandG_64 (src : BitVec 5) (g : Vector (BitVec 64) 31) (h : src.toNat < 31) :
    KitL1.operandG 64 src g = g[src.toNat] := by
  show (if src.toNat = 31 then 0#64 else g[src.toNat]?.getD 0) = _
  simp only [show src.toNat ≠ 31 by omega, ↓reduceIte, Vector.getElem?_eq_getElem h,
    Option.getD_some]

theorem movX19Z_val (g : Vector (BitVec 64) 31) :
    (Forms.LogicalShift.result .LogicalOp_ORR false (Forms.LogicalShift.Orr.operands movX19Z)
      (KitL1.onGpr g)).1 = 0#64 := by
  simp [Forms.LogicalShift.result, movX19Z, Forms.LogicalShift.Orr.operands, KitL1.onGpr,
    Forms.LogicalShift.value, Forms.VariableShift.shift, Forms.LogicalImm.applyOp,
    Forms.AddSubImm.opnd2, KitL1.rd64_G, KitL1.rd64G, lsl0, shl0]

theorem movX1_val (g : Vector (BitVec 64) 31) :
    (Forms.LogicalShift.result .LogicalOp_ORR false (Forms.LogicalShift.Orr.operands movX1)
      (KitL1.onGpr g)).1 = g[0] := by
  simp [Forms.LogicalShift.result, movX1, Forms.LogicalShift.Orr.operands, KitL1.onGpr,
    Forms.LogicalShift.value, Forms.VariableShift.shift, Forms.LogicalImm.applyOp,
    Forms.AddSubImm.opnd2, KitL1.rd64_G, KitL1.rd64G, lsl0, shl0]

theorem movX0_val (g : Vector (BitVec 64) 31) :
    (Forms.LogicalShift.result .LogicalOp_ORR false (Forms.LogicalShift.Orr.operands movX0)
      (KitL1.onGpr g)).1 = g[19] := by
  simp [Forms.LogicalShift.result, movX0, Forms.LogicalShift.Orr.operands, KitL1.onGpr,
    Forms.LogicalShift.value, Forms.VariableShift.shift, Forms.LogicalImm.applyOp,
    Forms.AddSubImm.opnd2, KitL1.rd64_G, KitL1.rd64G, lsl0, shl0]

theorem movzW21_val (g : Vector (BitVec 64) 31) :
    KitL1.moveWideG .MoveWideOp_Z movzW21 g = 0xa0000000#64 := by
  simp (config := {decide := true}) only [KitL1.moveWideG, movzW21, Forms.MoveWide.moveResult,
    ite_false]

theorem lsrX8_val (g : Vector (BitVec 64) 31) :
    KitL1.bitfieldG false true lsrX8 lsrX8W lsrX8T g = g[8] >>> 13 := by
  rw [bitfieldG_64 lsrX8 (by decide +kernel)]
  rw [KitL1.lsr64 _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rw [operandG_64 _ g (by decide)]
  simp [lsrX8]

theorem lsrX9_val (g : Vector (BitVec 64) 31) :
    KitL1.bitfieldG false true lsrX9 lsrX9W lsrX9T g = g[0] >>> 26 := by
  rw [bitfieldG_64 lsrX9 (by decide +kernel)]
  rw [KitL1.lsr64 _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rw [operandG_64 _ g (by decide)]
  simp [lsrX9]

theorem ubfxX10_val (g : Vector (BitVec 64) 31) :
    KitL1.bitfieldG false true ubfxX10 ubfxX10W ubfxX10T g = (g[0] >>> 16) &&& 0x1fff#64 := by
  rw [bitfieldG_64 ubfxX10 (by decide +kernel)]
  rw [KitL1.ubfx64 _ _ _ _ 13 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)]
  have hm : KitL1.lowMask64 13 = 0x1fff#64 := by decide +kernel
  rw [operandG_64 _ g (by decide), hm]
  simp [ubfxX10]

namespace Ent
variable (e : Ent)

theorem g11_8 : (e.gAt 11)[8] = e.hi.setWidth 64 := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g14_8 : (e.gAt 14)[8] = e.hi.setWidth 64 := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g15_8 : (e.gAt 15)[8] = e.hi.setWidth 64 >>> 13 := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g19_0 : (e.gAt 19)[0] = e.a := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g20_0 : (e.gAt 20)[0] = e.a := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g22_0 : (e.gAt 22)[0] = e.a := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g23_9 : (e.gAt 23)[9] = e.a >>> 26 := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g39_19 : (e.gAt 39)[19] = 0#64 := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

end Ent
end IsaWitness.Release.TwoRun.CalleeSummary.DecRef
