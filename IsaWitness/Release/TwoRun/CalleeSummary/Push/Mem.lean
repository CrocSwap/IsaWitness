/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Code
/-!
# `Release.TwoRun.CalleeSummary.Push.Mem`: the push fast path's memory and branch words (D2309 C1)

The decoded fields of the fast path's memory words (`stp`, `str`, `ldp`, `ldr`, `strb`, the
post-index `ldp`), its two conditional branches and the `ret`. For each one: its encoding is the
word (closed `decide +kernel`), and for the single loads and stores the program is the LDST kit's
(`rfl`).
-/
@[expose] public section
open IsaWitness.Forms.Impl
namespace IsaWitness.Release.TwoRun.CalleeSummary.Push
open IsaWitness.Release.Export
set_option maxRecDepth 100000

/-- Word 0: `stp x29, x30, [sp, #-32]!`. -/
def xStp : Forms.LoadStore.StpPre.Fields := ⟨1#1, 0x7c#7, 30#5, 31#5, 29#5⟩
/-- Word 1: `str x19, [sp, #16]`. -/
def xStrX19 : Forms.LoadStore.StrImmU.Fields := ⟨1#1, 2#12, 31#5, 19#5⟩
/-- Word 3: `ldp x8, x9, [x0, #8]`. -/
def xLdp : Forms.LoadStore.LdpOffset.Fields := ⟨1#1, 1#7, 9#5, 0#5, 8#5⟩
/-- Word 7: `b.ls` (+24). -/
def xBls : Forms.Branch.BCond.Fields := ⟨6#19, 9#4⟩
/-- Word 13: `ldr w8, [x0]`. -/
def xLdrW8 : Forms.LoadStore.LdrImmU.Fields := ⟨0#1, 0#12, 0#5, 8#5⟩
/-- Word 15: `b.eq` (+12). -/
def xBeq : Forms.Branch.BCond.Fields := ⟨3#19, 0#4⟩
/-- Word 18: `ldr x8, [x0, #8]`. -/
def xLdrX8 : Forms.LoadStore.LdrImmU.Fields := ⟨1#1, 1#12, 0#5, 8#5⟩
/-- Word 21: `strb w19, [x9, #24]`. -/
def xStrb : Forms.LoadStore.StrbImmU.Fields := ⟨24#12, 9#5, 19#5⟩
/-- Word 22: `str x8, [x0, #8]`. -/
def xStrX8 : Forms.LoadStore.StrImmU.Fields := ⟨1#1, 1#12, 0#5, 8#5⟩
/-- Word 23: `ldr x19, [sp, #16]`. -/
def xLdrX19 : Forms.LoadStore.LdrImmU.Fields := ⟨1#1, 2#12, 31#5, 19#5⟩
/-- Word 24: `ldp x29, x30, [sp], #32`. -/
def xLdpPost : Forms.LoadStore.LdpPost.Fields := ⟨1#1, 4#7, 30#5, 31#5, 29#5⟩
/-- Word 25: `ret`. -/
def xRet : Forms.Branch.RET.Fields := ⟨30#5⟩

theorem enc_0 : Forms.LoadStore.StpPre.encode xStp = word 0 := by decide +kernel
theorem enc_1 : Forms.LoadStore.StrImmU.data.encode xStrX19 = word 1 := by decide +kernel
theorem enc_3 : Forms.LoadStore.LdpOffset.encode xLdp = word 3 := by decide +kernel
theorem enc_7 : Forms.Branch.BCond.encode xBls = word 7 := by decide +kernel
theorem enc_13 : Forms.LoadStore.LdrImmU.data.encode xLdrW8 = word 13 := by decide +kernel
theorem enc_15 : Forms.Branch.BCond.encode xBeq = word 15 := by decide +kernel
theorem enc_18 : Forms.LoadStore.LdrImmU.data.encode xLdrX8 = word 18 := by decide +kernel
theorem enc_21 : Forms.LoadStore.StrbImmU.data.encode xStrb = word 21 := by decide +kernel
theorem enc_22 : Forms.LoadStore.StrImmU.data.encode xStrX8 = word 22 := by decide +kernel
theorem enc_23 : Forms.LoadStore.LdrImmU.data.encode xLdrX19 = word 23 := by decide +kernel
theorem enc_24 : Forms.LoadStore.LdpPost.encode xLdpPost = word 24 := by decide +kernel
theorem enc_25 : Forms.Branch.RET.encode xRet = word 25 := by decide +kernel

theorem prog_1 : Forms.LoadStore.StrImmU.execSpec.prog xStrX19 =
    LdstKit.storeUProg 64 31#5 19#5 16#64 := rfl
theorem prog_13 : Forms.LoadStore.LdrImmU.execSpec.prog xLdrW8 =
    LdstKit.loadUProg 32 32 false 0#5 8#5 0#64 := rfl
theorem prog_18 : Forms.LoadStore.LdrImmU.execSpec.prog xLdrX8 =
    LdstKit.loadUProg 64 64 false 0#5 8#5 8#64 := rfl
theorem prog_21 : Forms.LoadStore.StrbImmU.execSpec.prog xStrb =
    LdstKit.storeUProg 8 9#5 19#5 24#64 := rfl
theorem prog_22 : Forms.LoadStore.StrImmU.execSpec.prog xStrX8 =
    LdstKit.storeUProg 64 0#5 8#5 8#64 := rfl
theorem prog_23 : Forms.LoadStore.LdrImmU.execSpec.prog xLdrX19 =
    LdstKit.loadUProg 64 64 false 31#5 19#5 16#64 := rfl

end IsaWitness.Release.TwoRun.CalleeSummary.Push
