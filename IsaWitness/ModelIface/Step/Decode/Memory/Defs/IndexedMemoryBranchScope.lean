/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeCatalogue
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarIndexedMemoryBtt
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StrNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarIndexNoME
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.LdstKit IsaWitness.Std.Regime
open IsaWitness.Std.Forms.AddSubShift (rd64)

namespace IsaWitness.Std.UserView.Decode

set_option autoImplicit false

/-- The run-time prefix can advance choices while retaining the register scope for memory and
    exception entry. -/
structure IndexedMemoryBranchScope (context : State → Prop)
    (readBacking writeBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop) : Prop where
  stackEntry : ∀ {form : Form} (sites : List Nat) (s cut : State)
    (first second : Nat) (rn : BitVec 5) (_regs : cut.regs = (loadDecodeState form sites s).regs)
    (_ready : UserReady form s) (_off : Debug.Off s) (_encoding : ThisInstrA64 s.regs)
    (_matched : context s),
    LoadStackEntry rn (loadBaseState first second cut)
  takenBti : ∀ {form : Form} (sites : List Nat) (s cut : State)
    (_regs : cut.regs = (loadDecodeState form sites s).regs)
    (_ready : UserReady form s) (_off : Debug.Off s) (_encoding : ThisInstrA64 s.regs)
    (_matched : context s),
    TakenBtiEdge cut
  loadRead : ∀ {form : Form} (sites : List Nat) (s cut : State)
    (first second : Nat) (tag post : Bool) (rn : BitVec 5) (n : Nat) (offset : BitVec 64)
    (_regs : cut.regs = (loadDecodeState form sites s).regs) (_positive : 0 < n)
    (_ready : UserReady form s) (_off : Debug.Off s) (_encoding : ThisInstrA64 s.regs)
    (_matched : context s)
    (_scope : let atBase := loadBaseState first second cut
      let atRead := if rn.toNat = 31 then spCheckState atBase else atBase
      let base := if rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 rn atRead.regs
      (rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (if post then base else base + offset) n
            (loadAccess first second tag cut)),
    IndexedLoadReadReady rn n offset post (loadBaseState first second cut)
        (loadAccess first second tag cut)
  storeWrite : ∀ {form : Form} (sites : List Nat) (s cut : State)
    (first second : Nat) (tag post rtU : Bool) (rn : BitVec 5) (n : Nat) (offset : BitVec 64)
    (_regs : cut.regs = (loadDecodeState form sites s).regs)
    (_width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (_ready : UserReady form s) (_off : Debug.Off s) (_encoding : ThisInstrA64 s.regs)
    (_matched : context s)
    (_scope : let atBase := loadBaseState first second cut
      let baseRead := if rn.toNat = 31 then spCheckState atBase else atBase
      let base := if rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 rn baseRead.regs
      let atWrite := if rtU then bumpState 6 baseRead else baseRead
      (rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atWrite (if post then base else base + offset) n
            (storeAccess first second tag cut)),
    IndexedStoreWriteReady rn n offset post rtU (loadBaseState first second cut)
        (storeAccess first second tag cut)

end IsaWitness.Std.UserView.Decode
end
