/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.KitL1Bits
public import IsaWitness.ModelIface.Arch.Export.KitL1BitsM32

@[expose] public noncomputable section
namespace IsaWitness.Release.Export.KitL1
open IsaWitness.ModelIface.Model

/-- Recover NZCV from the 32-bit sum and the two unbounded sums. -/
theorem awc32_flags (x y : BitVec 32) (c : BitVec 1) :
    (AddWithCarry x y c).2 =
      BitVec.setWidth 1 (BitVec.join1 [BitVec.access (x + y + c.setWidth 32) 31]) +++
        (if IsZero (x + y + c.setWidth 32) then 1#1 else 0#1) +++
        (if ((x + y + c.setWidth 32).toNat : Int) = (x.toNat : Int) + y.toNat + c.toNat then 0#1
          else 1#1) +++
        (if (x + y + c.setWidth 32).toInt = x.toInt + y.toInt + c.toNat then 0#1 else 1#1) :=
  IsaWitness.ModelIface.KitL1BitsM.awc32_snd x y c

end IsaWitness.Release.Export.KitL1
