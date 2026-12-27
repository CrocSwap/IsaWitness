/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.KitL1Flags32

public section
namespace IsaWitness.Release.Export.Walk
open IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- The model's N bit at 32 bits is the sign bit. -/
theorem nbit32 (r : BitVec 32) :
    BitVec.setWidth 1 (BitVec.join1 [BitVec.access r 31]) = BitVec.ofBool r.msb := by
  simp only [BitVec.join1, BitVec.access, BitVec.msb, BitVec.getMsbD]
  rw [getElem!_pos r 31 (by decide)]
  simp
  cases r[31] <;> rfl

end IsaWitness.Release.Export.Walk
end
