/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Code
public import IsaWitness.Release.Export.LineCert.Next
/-! Encodings and LDST programs of the free path's memory words (as `DecRef.Mem`), by trace step
`k` (`word (idx k)`). -/
@[expose] public section
open IsaWitness.Forms.Impl
namespace IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
open IsaWitness.Release.Export
set_option maxRecDepth 100000

def x0 : Forms.LoadStore.LdrImmU.Fields := ⟨0#1, 1#12, 0#5, 9#5⟩
theorem enc_0 : Forms.LoadStore.LdrImmU.data.encode x0 = word (idx 0) := by decide +kernel
theorem prog_0 : Forms.LoadStore.LdrImmU.execSpec.prog x0 =
    IsaWitness.Forms.Impl.LdstKit.loadUProg 32 32 false 0#5 9#5 4#64 := rfl

def x12 : Forms.LoadStore.LdrImmU.Fields := ⟨1#1, 440#12, 8#5, 8#5⟩
theorem enc_12 : Forms.LoadStore.LdrImmU.data.encode x12 = word (idx 12) := by decide +kernel
theorem prog_12 : Forms.LoadStore.LdrImmU.execSpec.prog x12 =
    IsaWitness.Forms.Impl.LdstKit.loadUProg 64 64 false 8#5 8#5 3520#64 := rfl

def x18 : Forms.LoadStore.LdrImmU.Fields := ⟨1#1, 0#12, 0#5, 8#5⟩
theorem enc_18 : Forms.LoadStore.LdrImmU.data.encode x18 = word (idx 18) := by decide +kernel
theorem prog_18 : Forms.LoadStore.LdrImmU.execSpec.prog x18 =
    IsaWitness.Forms.Impl.LdstKit.loadUProg 64 64 false 0#5 8#5 0#64 := rfl

def x22 : Forms.LoadStore.LdrImmU.Fields := ⟨1#1, 3#12, 0#5, 8#5⟩
theorem enc_22 : Forms.LoadStore.LdrImmU.data.encode x22 = word (idx 22) := by decide +kernel
theorem prog_22 : Forms.LoadStore.LdrImmU.execSpec.prog x22 =
    IsaWitness.Forms.Impl.LdstKit.loadUProg 64 64 false 0#5 8#5 24#64 := rfl

def x23 : Forms.LoadStore.LdrImmU.Fields := ⟨0#1, 4#12, 0#5, 9#5⟩
theorem enc_23 : Forms.LoadStore.LdrImmU.data.encode x23 = word (idx 23) := by decide +kernel
theorem prog_23 : Forms.LoadStore.LdrImmU.execSpec.prog x23 =
    IsaWitness.Forms.Impl.LdstKit.loadUProg 32 32 false 0#5 9#5 16#64 := rfl

def x24 : Forms.LoadStore.StrImmU.Fields := ⟨1#1, 3#12, 0#5, 1#5⟩
theorem enc_24 : Forms.LoadStore.StrImmU.data.encode x24 = word (idx 24) := by decide +kernel
theorem prog_24 : Forms.LoadStore.StrImmU.execSpec.prog x24 =
    IsaWitness.Forms.Impl.LdstKit.storeUProg 64 0#5 1#5 24#64 := rfl

def x25 : Forms.LoadStore.StrImmU.Fields := ⟨1#1, 0#12, 1#5, 8#5⟩
theorem enc_25 : Forms.LoadStore.StrImmU.data.encode x25 = word (idx 25) := by decide +kernel
theorem prog_25 : Forms.LoadStore.StrImmU.execSpec.prog x25 =
    IsaWitness.Forms.Impl.LdstKit.storeUProg 64 1#5 8#5 0#64 := rfl

def x27 : Forms.LoadStore.StrImmU.Fields := ⟨0#1, 4#12, 0#5, 8#5⟩
theorem enc_27 : Forms.LoadStore.StrImmU.data.encode x27 = word (idx 27) := by decide +kernel
theorem prog_27 : Forms.LoadStore.StrImmU.execSpec.prog x27 =
    IsaWitness.Forms.Impl.LdstKit.storeUProg 32 0#5 8#5 16#64 := rfl

end IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
