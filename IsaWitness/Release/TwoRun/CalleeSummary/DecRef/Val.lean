/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.AluA
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.AluB
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.AluC
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Inv
public import IsaWitness.Release.Export.KitL1BitfieldVal
public import IsaWitness.ModelIface.Arch.Export.KitBitfieldM32
/-!
# `Release.TwoRun.CalleeSummary.DecRef.Val`: register values of the Local trace (D2309 C3)

The values the `AluA`/`AluB`/`AluC` words compute from a GPR file (`movX19Z_val`, `movX1_val`,
`movX0_val`, `movzW21_val`, `lsrW9_val`, `lsrX8_val`, `lsrX9_val`,
`ubfxX10_val`), and the trajectory GPRs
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

/-- `bitfieldG` at a width `n = 32`, the masks cast to 32 bits. -/
theorem bitfieldG_32 {n : Nat} (x : Forms.MaskImmediate.Fields) (h : n = 32) (wm tm : BitVec n)
    (g : Vector (BitVec 64) 31) :
    KitL1.bitfieldG false true x wm tm g =
      BitVec.setWidth 64 (Forms.Bitfield.result false true (KitL1.operandG 32 x.Rd g)
        (KitL1.operandG 32 x.Rn g) x.immr.toNat x.imms.toNat (h ▸ wm) (h ▸ tm)) := by
  subst h
  rfl

theorem operandG_32 (src : BitVec 5) (g : Vector (BitVec 64) 31) (h : src.toNat < 31) :
    KitL1.operandG 32 src g = g[src.toNat].setWidth 32 := by
  show (if src.toNat = 31 then 0#32 else BitVec.extractLsb 31 0 (g[src.toNat]?.getD 0)) = _
  simp only [show src.toNat ≠ 31 by omega, ↓reduceIte, Vector.getElem?_eq_getElem h,
    Option.getD_some]
  ext i hi
  simp [BitVec.extractLsb]

/-- `lsr wD, wN, #R` (UBFM `sf = 0`, `0 < R`): the 32-bit logical shift. -/
theorem lsr32 (dst src : BitVec 32) (R S : Nat) (wm tm : BitVec 32) (h0 : 0 < R) (hR : R < 32)
    (ht : tm = BitVec.allOnes 32 >>> R) (hwt : wm &&& tm = tm) :
    Forms.Bitfield.result false true dst src R S wm tm = src >>> R := by
  have hr : Forms.Bitfield.result false true dst src R S wm tm =
      IsaWitness.ModelIface.Model.ROR src R &&& wm &&& tm := by
    simp [Forms.Bitfield.result]
  rw [hr, BitVec.and_assoc, hwt, ht, IsaWitness.ModelIface.KitBitfieldM.ror32 src R h0 hR]
  ext i hi
  have hA : ∀ j, (4294967295#32).getLsbD j = decide (j < 32) := fun j => by
    rw [show (4294967295#32) = BitVec.allOnes 32 from rfl, BitVec.getLsbD_allOnes]
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_ushiftRight,
    BitVec.getElem_shiftLeft]
  by_cases hik : i < 32 - R
  · have h1 : R + i < 32 := by omega
    simp [hik, hA, h1]
  · have h1 : ¬ R + i < 32 := by omega
    simp [hik, hA, h1, BitVec.getLsbD_of_ge src (R + i) (by omega)]

theorem lsrW9_val (g : Vector (BitVec 64) 31) :
    KitL1.bitfieldG false true lsrW9 lsrW9W lsrW9T g = ((g[8].setWidth 32) >>> 26).setWidth 64 := by
  rw [bitfieldG_32 lsrW9 (by decide +kernel)]
  rw [lsr32 _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)]
  rw [operandG_32 _ g (by decide)]
  simp [lsrW9]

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
