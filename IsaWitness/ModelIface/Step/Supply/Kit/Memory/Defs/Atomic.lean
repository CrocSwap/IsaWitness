/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Ordered
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Ordered.Defs
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Atomic

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.MemStep IsaWitness.Std.Mem
open IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace IsaWitness.Std.LdstKit
noncomputable section
def casSingleProg (acquire release : Bool) (dsz regsize : Nat) (Rn Rs Rt : BitVec 5) : Prog :=
  .bump 4027 <|
  accAtomicOpProg .MemAtomicOp_CAS acquire release (Rn.toNat != 31) fun acc =>
  .peek (storeData dsz Rs) fun cmpVal =>
  .peek (storeData dsz Rt) fun newVal =>
  baseProg Rn fun addr =>
  .call (fun _ => .mem (.atomic addr cmpVal newVal acc)) fun d =>
    setX Rs (loadVal dsz regsize false d)
      (speExtendedTail (atomicArBit acquire release) 0#1 1#1 true)

/-! ## Atomic Load/Store Ops
    (`LDADD*`, `LDCLR*`, `LDEOR*`, `LDSET*`, `LDSMAX*`, `LDSMIN*`, `LDUMAX*`, `LDUMIN*`) -/

def swpSingleProg (acquire release : Bool) (dsz regsize : Nat) (Rn Rs Rt : BitVec 5) : Prog :=
  .bump 5017 <|
  accAtomicOpProg .MemAtomicOp_SWP acquire release (Rn.toNat != 31) fun acc =>
  baseProg Rn fun addr =>
  .peek (storeData dsz Rs) fun storeVal =>
  .choose 6 (.bits dsz) fun cmpVal =>
  .call (fun _ => .mem (.atomic addr cmpVal storeVal acc)) fun d =>
    setX Rt (loadVal dsz regsize false d)
      (speExtendedTail (atomicArBit acquire release) 0#1 1#1 true)

end
end IsaWitness.Std.LdstKit
namespace IsaWitness.Std.LdstKit
end IsaWitness.Std.LdstKit
