/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Atomic

@[expose] public noncomputable section

/-! Vocabulary moved from Core.P `Kit.Memory.Defs.Atomic`
(same names, D821/D822/D825), shared by Core.P and Step. -/
open IsaWitness.Std.SimdAccess
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.MemStep IsaWitness.Std.Mem
open IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit
def casSingleProg (acquire release : Bool) (dsz regsize : Nat) (Rn Rs Rt : BitVec 5) : Prog :=
  .bump 4027 <|
  accAtomicOpProg .MemAtomicOp_CAS acquire release (Rn.toNat != 31) fun acc =>
  .peek (storeData dsz Rs) fun cmpVal =>
  .peek (storeData dsz Rt) fun newVal =>
  baseProg Rn fun addr =>
  .call (fun _ => .mem (.atomic addr cmpVal newVal { acc with noret := Rs.toNat == 31 })) fun d =>
    setX Rs (loadVal dsz regsize false d)
      (speExtendedTail (atomicArBit acquire release) 0#1 1#1 true)
end IsaWitness.Std.LdstKit

namespace IsaWitness.Std.LdstKit
def swpSingleProg (acquire release : Bool) (dsz regsize : Nat) (Rn Rs Rt : BitVec 5) : Prog :=
  .bump 5017 <|
  accAtomicOpProg .MemAtomicOp_SWP acquire release (Rn.toNat != 31) fun acc =>
  baseProg Rn fun addr =>
  .peek (storeData dsz Rs) fun storeVal =>
  .choose 6 (.bits dsz) fun cmpVal =>
  .call (fun _ => .mem (.atomic addr cmpVal storeVal { acc with noret := Rt.toNat == 31 })) fun d =>
    setX Rt (loadVal dsz regsize false d)
      (speExtendedTail (atomicArBit acquire release) 0#1 1#1 true)
end IsaWitness.Std.LdstKit
