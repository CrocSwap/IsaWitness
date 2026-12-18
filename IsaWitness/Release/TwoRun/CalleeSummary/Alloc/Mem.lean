/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Code
public import IsaWitness.Release.Export.LineCert.Next
/-! Encodings and LDST programs of the allocation words. -/
@[expose] public section
open IsaWitness.Forms.Impl
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc
open IsaWitness.Release.Export
set_option maxRecDepth 100000

def x1 : Forms.LoadStore.StrImmU.Fields := ⟨1#1, 2#12, 31#5, 19#5⟩
theorem enc_1 : Forms.LoadStore.StrImmU.data.encode x1 = word 1 := by decide +kernel
theorem prog_1 : Forms.LoadStore.StrImmU.execSpec.prog x1 =
    IsaWitness.Forms.Impl.LdstKit.storeUProg 64 31#5 19#5 16#64 := rfl

def x13 : Forms.LoadStore.LdrImmU.Fields := ⟨1#1, 35#12, 9#5, 9#5⟩
theorem enc_13 : Forms.LoadStore.LdrImmU.data.encode x13 = word 13 := by decide +kernel
theorem prog_13 : Forms.LoadStore.LdrImmU.execSpec.prog x13 =
    IsaWitness.Forms.Impl.LdstKit.loadUProg 64 64 false 9#5 9#5 280#64 := rfl

def x14 : Forms.LoadStore.StrImmU.Fields := ⟨1#1, 0#12, 10#5, 11#5⟩
theorem enc_14 : Forms.LoadStore.StrImmU.data.encode x14 = word 14 := by decide +kernel
theorem prog_14 : Forms.LoadStore.StrImmU.execSpec.prog x14 =
    IsaWitness.Forms.Impl.LdstKit.storeUProg 64 10#5 11#5 0#64 := rfl

def x15 : Forms.LoadStore.LdrImmU.Fields := ⟨1#1, 1#12, 9#5, 0#5⟩
theorem enc_15 : Forms.LoadStore.LdrImmU.data.encode x15 = word 15 := by decide +kernel
theorem prog_15 : Forms.LoadStore.LdrImmU.execSpec.prog x15 =
    IsaWitness.Forms.Impl.LdstKit.loadUProg 64 64 false 9#5 0#5 8#64 := rfl

def x17 : Forms.LoadStore.LdrImmU.Fields := ⟨1#1, 0#12, 0#5, 8#5⟩
theorem enc_17 : Forms.LoadStore.LdrImmU.data.encode x17 = word 17 := by decide +kernel
theorem prog_17 : Forms.LoadStore.LdrImmU.execSpec.prog x17 =
    IsaWitness.Forms.Impl.LdstKit.loadUProg 64 64 false 0#5 8#5 0#64 := rfl

def x18 : Forms.LoadStore.LdrImmU.Fields := ⟨0#1, 4#12, 9#5, 10#5⟩
theorem enc_18 : Forms.LoadStore.LdrImmU.data.encode x18 = word 18 := by decide +kernel
theorem prog_18 : Forms.LoadStore.LdrImmU.execSpec.prog x18 =
    IsaWitness.Forms.Impl.LdstKit.loadUProg 32 32 false 9#5 10#5 16#64 := rfl

def x19 : Forms.LoadStore.StrImmU.Fields := ⟨1#1, 0#12, 0#5, 31#5⟩
theorem enc_19 : Forms.LoadStore.StrImmU.data.encode x19 = word 19 := by decide +kernel
theorem prog_19 : Forms.LoadStore.StrImmU.execSpec.prog x19 =
    IsaWitness.Forms.Impl.LdstKit.storeUProg 64 0#5 31#5 0#64 := rfl

def x20 : Forms.LoadStore.StrImmU.Fields := ⟨1#1, 1#12, 9#5, 8#5⟩
theorem enc_20 : Forms.LoadStore.StrImmU.data.encode x20 = word 20 := by decide +kernel
theorem prog_20 : Forms.LoadStore.StrImmU.execSpec.prog x20 =
    IsaWitness.Forms.Impl.LdstKit.storeUProg 64 9#5 8#5 8#64 := rfl

def x22 : Forms.LoadStore.StrImmU.Fields := ⟨0#1, 4#12, 9#5, 8#5⟩
theorem enc_22 : Forms.LoadStore.StrImmU.data.encode x22 = word 22 := by decide +kernel
theorem prog_22 : Forms.LoadStore.StrImmU.execSpec.prog x22 =
    IsaWitness.Forms.Impl.LdstKit.storeUProg 32 9#5 8#5 16#64 := rfl

def x23 : Forms.LoadStore.StrhImmU.Fields := ⟨2#12, 0#5, 19#5⟩
theorem enc_23 : Forms.LoadStore.StrhImmU.data.encode x23 = word 23 := by decide +kernel
theorem prog_23 : Forms.LoadStore.StrhImmU.execSpec.prog x23 =
    IsaWitness.Forms.Impl.LdstKit.storeUProg 16 0#5 19#5 4#64 := rfl

def x24 : Forms.LoadStore.LdrImmU.Fields := ⟨1#1, 2#12, 31#5, 19#5⟩
theorem enc_24 : Forms.LoadStore.LdrImmU.data.encode x24 = word 24 := by decide +kernel
theorem prog_24 : Forms.LoadStore.LdrImmU.execSpec.prog x24 =
    IsaWitness.Forms.Impl.LdstKit.loadUProg 64 64 false 31#5 19#5 16#64 := rfl

def x0 : Forms.LoadStore.StpPre.Fields := ⟨1#1, 0x7c#7, 30#5, 31#5, 29#5⟩
theorem enc_0 : Forms.LoadStore.StpPre.encode x0 = word 0 := by decide +kernel

def x10 : Forms.LoadStore.LdpOffset.Fields := ⟨1#1, 0#7, 8#5, 10#5, 11#5⟩
theorem enc_10 : Forms.LoadStore.LdpOffset.encode x10 = word 10 := by decide +kernel

def x16 : Forms.Branch.CBZ.Fields := ⟨1#1, 11#19, 0#5⟩
theorem enc_16 : Forms.Branch.CBZ.encode x16 = word 16 := by decide +kernel

def x25 : Forms.LoadStore.LdpPost.Fields := ⟨1#1, 4#7, 30#5, 31#5, 29#5⟩
theorem enc_25 : Forms.LoadStore.LdpPost.encode x25 = word 25 := by decide +kernel

def x26 : Forms.Branch.RET.Fields := ⟨30#5⟩
theorem enc_26 : Forms.Branch.RET.encode x26 = word 26 := by decide +kernel

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
