/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.KitL1BitfieldVal
public import IsaWitness.Release.Export.TwoRunWalkWordResult

/-! Project unsigned bitfield operations on a general register file. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.Walk.WordResult
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false

variable (g : Vector (BitVec 64) 31) (x : MaskImmediate.Fields)
  (wm tm : BitVec 64) (src : BitVec 5)

theorem shiftRight (r : Nat) (reg : x.Rn = src) (hr : r < 64) (rot : x.immr.toNat = r)
    (mask : tm = IsaWitness.Release.Export.KitL1.lowMask64 (64 - r)) (part : wm &&& tm = tm) :
    IsaWitness.Release.Export.KitL1.bitfieldG false true x wm tm g = IsaWitness.Release.Export.KitL1.rd64G src g >>> r := by
  unfold IsaWitness.Release.Export.KitL1.bitfieldG
  rw [rot,reg,IsaWitness.Release.Export.KitL1.lsr64 _ _ _ _ _ _ hr mask part,BitVec.setWidth_eq]
  rfl

end IsaWitness.Release.Export.Walk.WordResult
end
