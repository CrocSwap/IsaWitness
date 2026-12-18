/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Code
public import IsaWitness.Release.Export.LineCert.Next
/-! Encodings and LDST programs of the Local trace's memory words (as `Alloc.Mem`), by trace
step `k` (`word (idx k)`). -/
@[expose] public section
open IsaWitness.Forms.Impl
namespace IsaWitness.Release.TwoRun.CalleeSummary.DecRef
open IsaWitness.Release.Export
set_option maxRecDepth 100000

def x0 : Forms.LoadStore.StpPre.Fields := ⟨1#1, 0x78#7, 30#5, 31#5, 29#5⟩
theorem enc_0 : Forms.LoadStore.StpPre.data.encode x0 = word (idx 0) := by decide +kernel

def x1 : Forms.LoadStore.StpOffset.Fields := ⟨1#1, 2#7, 23#5, 31#5, 24#5⟩
theorem enc_1 : Forms.LoadStore.StpOffset.data.encode x1 = word (idx 1) := by decide +kernel

def x2 : Forms.LoadStore.StpOffset.Fields := ⟨1#1, 4#7, 21#5, 31#5, 22#5⟩
theorem enc_2 : Forms.LoadStore.StpOffset.data.encode x2 = word (idx 2) := by decide +kernel

def x3 : Forms.LoadStore.StpOffset.Fields := ⟨1#1, 6#7, 19#5, 31#5, 20#5⟩
theorem enc_3 : Forms.LoadStore.StpOffset.data.encode x3 = word (idx 3) := by decide +kernel

def x5 : Forms.LoadStore.LdrImmU.Fields := ⟨0#1, 0#12, 0#5, 8#5⟩
theorem enc_5 : Forms.LoadStore.LdrImmU.data.encode x5 = word (idx 5) := by decide +kernel
theorem prog_5 : Forms.LoadStore.LdrImmU.execSpec.prog x5 =
    IsaWitness.Forms.Impl.LdstKit.loadUProg 32 32 false 0#5 8#5 0#64 := rfl

def x10 : Forms.LoadStore.LdrImmU.Fields := ⟨0#1, 1#12, 0#5, 8#5⟩
theorem enc_10 : Forms.LoadStore.LdrImmU.data.encode x10 = word (idx 10) := by decide +kernel
theorem prog_10 : Forms.LoadStore.LdrImmU.execSpec.prog x10 =
    IsaWitness.Forms.Impl.LdstKit.loadUProg 32 32 false 0#5 8#5 4#64 := rfl

def x21 : Forms.LoadStore.LdrImmU.Fields := ⟨1#1, 448#12, 8#5, 8#5⟩
theorem enc_21 : Forms.LoadStore.LdrImmU.data.encode x21 = word (idx 21) := by decide +kernel
theorem prog_21 : Forms.LoadStore.LdrImmU.execSpec.prog x21 =
    IsaWitness.Forms.Impl.LdstKit.loadUProg 64 64 false 8#5 8#5 3584#64 := rfl

def x27 : Forms.LoadStore.LdrImmU.Fields := ⟨1#1, 0#12, 0#5, 8#5⟩
theorem enc_27 : Forms.LoadStore.LdrImmU.data.encode x27 = word (idx 27) := by decide +kernel
theorem prog_27 : Forms.LoadStore.LdrImmU.execSpec.prog x27 =
    IsaWitness.Forms.Impl.LdstKit.loadUProg 64 64 false 0#5 8#5 0#64 := rfl

def x31 : Forms.LoadStore.LdrImmU.Fields := ⟨1#1, 3#12, 0#5, 8#5⟩
theorem enc_31 : Forms.LoadStore.LdrImmU.data.encode x31 = word (idx 31) := by decide +kernel
theorem prog_31 : Forms.LoadStore.LdrImmU.execSpec.prog x31 =
    IsaWitness.Forms.Impl.LdstKit.loadUProg 64 64 false 0#5 8#5 24#64 := rfl

def x32 : Forms.LoadStore.LdrImmU.Fields := ⟨0#1, 4#12, 0#5, 9#5⟩
theorem enc_32 : Forms.LoadStore.LdrImmU.data.encode x32 = word (idx 32) := by decide +kernel
theorem prog_32 : Forms.LoadStore.LdrImmU.execSpec.prog x32 =
    IsaWitness.Forms.Impl.LdstKit.loadUProg 32 32 false 0#5 9#5 16#64 := rfl

def x33 : Forms.LoadStore.StrImmU.Fields := ⟨1#1, 3#12, 0#5, 1#5⟩
theorem enc_33 : Forms.LoadStore.StrImmU.data.encode x33 = word (idx 33) := by decide +kernel
theorem prog_33 : Forms.LoadStore.StrImmU.execSpec.prog x33 =
    IsaWitness.Forms.Impl.LdstKit.storeUProg 64 0#5 1#5 24#64 := rfl

def x34 : Forms.LoadStore.StrImmU.Fields := ⟨1#1, 0#12, 1#5, 8#5⟩
theorem enc_34 : Forms.LoadStore.StrImmU.data.encode x34 = word (idx 34) := by decide +kernel
theorem prog_34 : Forms.LoadStore.StrImmU.execSpec.prog x34 =
    IsaWitness.Forms.Impl.LdstKit.storeUProg 64 1#5 8#5 0#64 := rfl

def x36 : Forms.LoadStore.StrImmU.Fields := ⟨0#1, 4#12, 0#5, 8#5⟩
theorem enc_36 : Forms.LoadStore.StrImmU.data.encode x36 = word (idx 36) := by decide +kernel
theorem prog_36 : Forms.LoadStore.StrImmU.execSpec.prog x36 =
    IsaWitness.Forms.Impl.LdstKit.storeUProg 32 0#5 8#5 16#64 := rfl

def x41 : Forms.LoadStore.LdpOffset.Fields := ⟨1#1, 6#7, 19#5, 31#5, 20#5⟩
theorem enc_41 : Forms.LoadStore.LdpOffset.data.encode x41 = word (idx 41) := by decide +kernel

def x42 : Forms.LoadStore.LdpOffset.Fields := ⟨1#1, 4#7, 21#5, 31#5, 22#5⟩
theorem enc_42 : Forms.LoadStore.LdpOffset.data.encode x42 = word (idx 42) := by decide +kernel

def x43 : Forms.LoadStore.LdpOffset.Fields := ⟨1#1, 2#7, 23#5, 31#5, 24#5⟩
theorem enc_43 : Forms.LoadStore.LdpOffset.data.encode x43 = word (idx 43) := by decide +kernel

def x44 : Forms.LoadStore.LdpPost.Fields := ⟨1#1, 8#7, 30#5, 31#5, 29#5⟩
theorem enc_44 : Forms.LoadStore.LdpPost.data.encode x44 = word (idx 44) := by decide +kernel

end IsaWitness.Release.TwoRun.CalleeSummary.DecRef
