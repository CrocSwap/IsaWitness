/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Mem
/-!
# `Release.Function.IsCanonical.Mem2`: the fields of words 15-25 (D2496 Ph1 I2)

The frame (`stp` pre-index, `str`, two `stp`), `mov x29, sp`, `mov w0, #40`, the four packing
`orr`s (`lsl #32`) and the `bl` to the allocator, each with its encoding by `decide`.
-/
@[expose] public section
set_option autoImplicit false
open IsaWitness.Forms.Impl

namespace IsaWitness.Release.Function.IsCanonical
open IsaWitness.Release.Export

/-- Word 15: `stp x29, x30, [sp, #-64]!`. -/
def x15 : Forms.LoadStore.StpPre.Fields := ⟨1#1, 0x78#7, 30#5, 31#5, 29#5⟩
theorem enc_15 : Forms.LoadStore.StpPre.encode x15 = word 15 := by decide +kernel
/-- Word 16: `str x23, [sp, #16]`. -/
def x16 : Forms.LoadStore.StrImmU.Fields := ⟨1#1, 2#12, 31#5, 23#5⟩
theorem enc_16 : Forms.LoadStore.StrImmU.encode x16 = word 16 := by decide +kernel
/-- Word 17: `stp x22, x21, [sp, #32]`. -/
def x17 : Forms.LoadStore.StpOffset.Fields := ⟨1#1, 4#7, 21#5, 31#5, 22#5⟩
theorem enc_17 : Forms.LoadStore.StpOffset.encode x17 = word 17 := by decide +kernel
/-- Word 18: `stp x20, x19, [sp, #48]`. -/
def x18 : Forms.LoadStore.StpOffset.Fields := ⟨1#1, 6#7, 19#5, 31#5, 20#5⟩
theorem enc_18 : Forms.LoadStore.StpOffset.encode x18 = word 18 := by decide +kernel
/-- Word 19: `mov x29, sp` (`add x29, sp, #0`). -/
def x19 : Forms.AddSubImm.Fields := ⟨1#1, 29#5, 31#5, 0#12, 0#1⟩
theorem enc_19 : Forms.AddSubImm.Add.data.encode x19 = word 19 := by decide +kernel
/-- Word 20: `mov w0, #0x28` (`movz`). -/
def x20 : Forms.MoveWide.Fields := ⟨0#1, 0#2, 0x28#16, 0#5⟩
theorem enc_20 : Forms.MoveWide.Movz.data.encode x20 = word 20 := by decide +kernel
/-- Word 21: `orr x20, x8, x9, lsl #32`. -/
def x21 : Forms.LogicalShift.Orr.Fields := ⟨1#1, 0#2, 9#5, 32#6, 8#5, 20#5⟩
theorem enc_21 : Forms.LogicalShift.Orr.data.encode x21 = word 21 := by decide +kernel
/-- Word 22: `orr x21, x10, x11, lsl #32`. -/
def x22 : Forms.LogicalShift.Orr.Fields := ⟨1#1, 0#2, 11#5, 32#6, 10#5, 21#5⟩
theorem enc_22 : Forms.LogicalShift.Orr.data.encode x22 = word 22 := by decide +kernel
/-- Word 23: `orr x22, x12, x13, lsl #32`. -/
def x23 : Forms.LogicalShift.Orr.Fields := ⟨1#1, 0#2, 13#5, 32#6, 12#5, 22#5⟩
theorem enc_23 : Forms.LogicalShift.Orr.data.encode x23 = word 23 := by decide +kernel
/-- Word 24: `orr x23, x14, x15, lsl #32`. -/
def x24 : Forms.LogicalShift.Orr.Fields := ⟨1#1, 0#2, 15#5, 32#6, 14#5, 23#5⟩
theorem enc_24 : Forms.LogicalShift.Orr.data.encode x24 = word 24 := by decide +kernel
/-- Word 25: `bl` the allocator (`0x14e1bc`). -/
def x25 : BitVec 26 := 0x3fdbf3a#26
theorem enc_25 : Forms.Branch.BL.encode x25 = word 25 := by decide +kernel

end IsaWitness.Release.Function.IsCanonical
