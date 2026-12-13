/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeCatalogue
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarImmediateMemoryBtt
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StrNoME
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.LdstKit
open IsaWitness.Std.Forms.AddSubShift (rd64)

namespace IsaWitness.Std.UserView.Decode

set_option autoImplicit false

/-- Entry and physical access obligations for scalar memory decoder prefixes. -/
structure ScalarMemoryBranchScope (context : State → Prop)
    (readBacking writeBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop) : Prop where
  bti : BranchBtiScope context
  branchTargetTaken : ∀ {form : Form} (sites : List Nat) (s : State),
    UserReady form s → Debug.Off s → ThisInstrA64 s.regs → context s →
    let t := loadDecodeState form sites s
    ∃ final, AArch64_BranchTargetException (pcBits t) t = .error (.User (.Error_ExceptionTaken ()))
        final
  stackEntry : ∀ {form : Form} (sites : List Nat) (s : State)
    (first second : Nat) (rn : BitVec 5) (_ready : UserReady form s) (_off : Debug.Off s)
    (_encoding : ThisInstrA64 s.regs) (_configured : context s),
    LoadStackEntry rn (loadBaseState first second (loadDecodeState form sites s))
  loadRead : ∀ {form : Form} (sites : List Nat) (s : State)
    (first second : Nat) (tag : Bool) (rn : BitVec 5) (n : Nat) (offset : BitVec 64)
    (_positive : 0 < n) (_ready : UserReady form s) (_off : Debug.Off s)
    (_encoding : ThisInstrA64 s.regs) (_matched : context s)
    (_backing : let decoded := loadDecodeState form sites s
      let atBase := loadBaseState first second decoded
      let atRead := if rn.toNat = 31 then spCheckState atBase else atBase
      let base := if rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 rn atRead.regs
      (rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + offset) n (loadAccess first second tag decoded)),
    LoadReadReady rn n offset (loadBaseState first second (loadDecodeState form sites s))
      (loadAccess first second tag (loadDecodeState form sites s))
  storeWrite : ∀ {form : Form} (sites : List Nat) (s : State)
    (first second : Nat) (tag : Bool) (rn rt : BitVec 5) (dsz : Nat) (offset : BitVec 64)
    (_width : dbytes dsz = 1 ∨ dbytes dsz = 2 ∨ dbytes dsz = 4 ∨ dbytes dsz = 8 ∨ dbytes dsz = 16)
    (_ready : UserReady form s) (_off : Debug.Off s)
    (_encoding : ThisInstrA64 s.regs) (_matched : context s)
    (_scope : let decoded := loadDecodeState form sites s
      let atBase := loadBaseState first second decoded
      let atWrite := if rn.toNat = 31 then spCheckState atBase else atBase
      let base := if rn.toNat = 31 then atWrite.regs.SP_EL0 else rd64 rn atWrite.regs
      (rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atWrite (base + offset) (dbytes dsz) (storeAccess first second tag decoded)),
    StoreWriteReady rn rt dsz offset (loadBaseState first second (loadDecodeState form sites s))
      (storeAccess first second tag (loadDecodeState form sites s))

end IsaWitness.Std.UserView.Decode
end
