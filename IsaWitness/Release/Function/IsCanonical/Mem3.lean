/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Mem2
/-!
# `Release.Function.IsCanonical.Mem3`: the fields of words 26-35 (D2496 Ph1 I3b)

Segment B, after the allocator returns: the limb and header stores into the new object (three
`stp`), the modulus pointer load (`adrp`, two `ldr`), the header copy (`ldrh`, `mov w8, #1`),
`mov x19, x0` and the `bl` to `lessThanBit`, each with its encoding by `decide`.
-/
@[expose] public section
set_option autoImplicit false
open IsaWitness.Forms.Impl

namespace IsaWitness.Release.Function.IsCanonical
open IsaWitness.Release.Export

/-- Word 26: `stp x20, x21, [x0, #8]`. -/
def x26 : Forms.LoadStore.StpOffset.Fields := ⟨1#1, 1#7, 21#5, 0#5, 20#5⟩
theorem enc_26 : Forms.LoadStore.StpOffset.encode x26 = word 26 := by decide +kernel
/-- Word 27: `adrp x10, 0x45a000`. -/
def x27 : Forms.AddressRelative.Adrp.Fields := ⟨0#2, 0x9f#19, 10#5⟩
theorem enc_27 : Forms.AddressRelative.Adrp.encode x27 = word 27 := by decide +kernel
/-- Word 28: `ldrh w9, [x0, #4]`. -/
def x28 : Forms.LoadStore.LdrhImmU.Fields := ⟨2#12, 0#5, 9#5⟩
theorem enc_28 : Forms.LoadStore.LdrhImmU.encode x28 = word 28 := by decide +kernel
/-- Word 29: `ldr x10, [x10, #3728]`. -/
def x29 : Forms.LoadStore.LdrImmU.Fields := ⟨1#1, 466#12, 10#5, 10#5⟩
theorem enc_29 : Forms.LoadStore.LdrImmU.encode x29 = word 29 := by decide +kernel
/-- Word 30: `mov w8, #1`. -/
def x30 : Forms.MoveWide.Fields := ⟨0#1, 0#2, 1#16, 8#5⟩
theorem enc_30 : Forms.MoveWide.Movz.data.encode x30 = word 30 := by decide +kernel
/-- Word 31: `mov x19, x0` (`orr x19, xzr, x0`). -/
def x31 : Forms.LogicalShift.Orr.Fields := ⟨1#1, 0#2, 0#5, 0#6, 31#5, 19#5⟩
theorem enc_31 : Forms.LogicalShift.Orr.data.encode x31 = word 31 := by decide +kernel
/-- Word 32: `stp w8, w9, [x0]`. -/
def x32 : Forms.LoadStore.StpOffset.Fields := ⟨0#1, 0#7, 9#5, 0#5, 8#5⟩
theorem enc_32 : Forms.LoadStore.StpOffset.encode x32 = word 32 := by decide +kernel
/-- Word 33: `ldr x1, [x10]`. -/
def x33 : Forms.LoadStore.LdrImmU.Fields := ⟨1#1, 0#12, 10#5, 1#5⟩
theorem enc_33 : Forms.LoadStore.LdrImmU.encode x33 = word 33 := by decide +kernel
/-- Word 34: `stp x22, x23, [x0, #24]`. -/
def x34 : Forms.LoadStore.StpOffset.Fields := ⟨1#1, 3#7, 23#5, 0#5, 22#5⟩
theorem enc_34 : Forms.LoadStore.StpOffset.encode x34 = word 34 := by decide +kernel
/-- Word 35: `bl lessThanBit` (`0x1ca878`). -/
def x35 : BitVec 26 := 0x3ffb0df#26
theorem enc_35 : Forms.Branch.BL.encode x35 = word 35 := by decide +kernel

end IsaWitness.Release.Function.IsCanonical
