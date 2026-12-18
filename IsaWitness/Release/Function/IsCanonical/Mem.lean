/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Code
public import IsaWitness.Release.Export.LineCert.Next
/-!
# `Release.Function.IsCanonical.Mem`: the early exit's decoded words (D2496 Ph1)

The fields of segment E's words: the four `ldp` (offset), the eight 64-bit `orr` (shifted register,
shift 0) and the 32-bit `mov w0, wzr`, the `tst`, the `b.eq` and the `ret`. Each encoding is the
word (closed `decide +kernel`).
-/
@[expose] public section
open IsaWitness.Forms.Impl
namespace IsaWitness.Release.Function.IsCanonical
open IsaWitness.Release.Export

/-- Word 0: `ldp x8, x9, [x0, #8]`. -/
def x0 : Forms.LoadStore.LdpOffset.Fields := ⟨1#1, 1#7, 9#5, 0#5, 8#5⟩
theorem enc_0 : Forms.LoadStore.LdpOffset.encode x0 = word 0 := by decide +kernel
/-- Word 1: `ldp x10, x11, [x0, #24]`. -/
def x1 : Forms.LoadStore.LdpOffset.Fields := ⟨1#1, 3#7, 11#5, 0#5, 10#5⟩
theorem enc_1 : Forms.LoadStore.LdpOffset.encode x1 = word 1 := by decide +kernel
/-- Word 2: `ldp x12, x13, [x0, #40]`. -/
def x2 : Forms.LoadStore.LdpOffset.Fields := ⟨1#1, 5#7, 13#5, 0#5, 12#5⟩
theorem enc_2 : Forms.LoadStore.LdpOffset.encode x2 = word 2 := by decide +kernel
/-- Word 6: `ldp x14, x15, [x0, #56]`. -/
def x6 : Forms.LoadStore.LdpOffset.Fields := ⟨1#1, 7#7, 15#5, 0#5, 14#5⟩
theorem enc_6 : Forms.LoadStore.LdpOffset.encode x6 = word 6 := by decide +kernel

/-- Word 3: `orr x15, x8, x9`. -/
def x3 : Forms.LogicalShift.Orr.Fields := ⟨1#1, 0#2, 9#5, 0#6, 8#5, 15#5⟩
theorem enc_3 : Forms.LogicalShift.Orr.data.encode x3 = word 3 := by decide +kernel
/-- Word 4: `orr x16, x10, x11`. -/
def x4 : Forms.LogicalShift.Orr.Fields := ⟨1#1, 0#2, 11#5, 0#6, 10#5, 16#5⟩
theorem enc_4 : Forms.LogicalShift.Orr.data.encode x4 = word 4 := by decide +kernel
/-- Word 5: `orr x16, x15, x16`. -/
def x5 : Forms.LogicalShift.Orr.Fields := ⟨1#1, 0#2, 16#5, 0#6, 15#5, 16#5⟩
theorem enc_5 : Forms.LogicalShift.Orr.data.encode x5 = word 5 := by decide +kernel
/-- Word 7: `orr x17, x12, x13`. -/
def x7 : Forms.LogicalShift.Orr.Fields := ⟨1#1, 0#2, 13#5, 0#6, 12#5, 17#5⟩
theorem enc_7 : Forms.LogicalShift.Orr.data.encode x7 = word 7 := by decide +kernel
/-- Word 8: `orr x17, x17, x14`. -/
def x8 : Forms.LogicalShift.Orr.Fields := ⟨1#1, 0#2, 14#5, 0#6, 17#5, 17#5⟩
theorem enc_8 : Forms.LogicalShift.Orr.data.encode x8 = word 8 := by decide +kernel
/-- Word 9: `orr x16, x16, x17`. -/
def x9 : Forms.LogicalShift.Orr.Fields := ⟨1#1, 0#2, 17#5, 0#6, 16#5, 16#5⟩
theorem enc_9 : Forms.LogicalShift.Orr.data.encode x9 = word 9 := by decide +kernel
/-- Word 10: `orr x16, x16, x15`. -/
def x10 : Forms.LogicalShift.Orr.Fields := ⟨1#1, 0#2, 15#5, 0#6, 16#5, 16#5⟩
theorem enc_10 : Forms.LogicalShift.Orr.data.encode x10 = word 10 := by decide +kernel
/-- Word 13: `mov w0, wzr` (32-bit `orr w0, wzr, wzr`). -/
def x13 : Forms.LogicalShift.Orr.Fields := ⟨0#1, 0#2, 31#5, 0#6, 31#5, 0#5⟩
theorem enc_13 : Forms.LogicalShift.Orr.data.encode x13 = word 13 := by decide +kernel

/-- Word 11: `tst x16, #0xffffffff00000000` (`ands xzr, x16, #imm`). -/
def x11 : Forms.MaskImmediate.Fields := ⟨1#1, 1#1, 32#6, 31#6, 16#5, 31#5⟩
theorem enc_11 : Forms.LogicalImm.Ands.data.encode x11 = word 11 := by decide +kernel
/-- Word 12: `b.eq` (+12), not taken on the early exit. -/
def x12 : Forms.Branch.BCond.Fields := ⟨3#19, 0#4⟩
theorem enc_12 : Forms.Branch.BCond.encode x12 = word 12 := by decide +kernel
/-- Word 14: `ret`. -/
def x14 : Forms.Branch.RET.Fields := ⟨30#5⟩
theorem enc_14 : Forms.Branch.RET.encode x14 = word 14 := by decide +kernel

end IsaWitness.Release.Function.IsCanonical
