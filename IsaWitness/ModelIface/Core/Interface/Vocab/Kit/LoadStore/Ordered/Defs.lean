/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Ordered.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.Memory.Defs.AccDescAtomicEL0

@[expose] public noncomputable section

/-! Vocabulary moved from Core.P `Kit.LoadStore.Ordered.Defs` with the same names (D821/D822/D825):
shared by Core.P and Step. -/
open IsaWitness.Std.SimdAccess
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.MemStep IsaWitness.Std.Mem
open IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit
def orderedLoadProg (dsz regsize : Nat) (limitedordered : Bool) (Rn Rt : BitVec 5) : Prog :=
  .bump 4430 <| .bump 4431 <| .bump 4432 <|
  (if limitedordered then accLORProg .MemOp_LOAD (Rn.toNat != 31)
   else accAcqRelProg .MemOp_LOAD (Rn.toNat != 31)) fun acc =>
  baseProg Rn fun addr =>
  .call (fun _ => .mem (.read addr (dbytes dsz) acc)) fun d =>
    setX Rt (loadVal dsz regsize false (Sail.BitVec.castWidth d))
      (speExtendedTail 1#1 0#1 0#1 true)
end IsaWitness.Std.LdstKit

namespace IsaWitness.Std.LdstKit
def orderedStoreProg (dsz : Nat) (limitedordered : Bool) (Rn Rt : BitVec 5) (offset : Int) : Prog :=
  .bump 4430 <| .bump 4431 <| .bump 4432 <|
  (if limitedordered then accLORProg .MemOp_STORE (Rn.toNat != 31)
   else accAcqRelProg .MemOp_STORE (Rn.toNat != 31)) fun acc =>
  baseProg Rn fun addr =>
  .peek (storeData dsz Rt) fun d =>
  .call (fun _ =>
      .mem (.write (BitVec.addInt addr offset) (dbytes dsz) acc (Sail.BitVec.castWidth d))) fun _ =>
    speExtendedTail 1#1 0#1 0#1 false
end IsaWitness.Std.LdstKit

namespace IsaWitness.Std.LdstKit
def rcpcLoadProg (dsz regsize : Nat) (Rn Rt : BitVec 5) : Prog :=
  .bump 4397 <|
  accLDAcqPCProg (Rn.toNat != 31) fun acc =>
  baseProg Rn fun addr =>
  .call (fun _ => .mem (.read addr (dbytes dsz) acc)) fun d =>
    setX Rt (loadVal dsz regsize false (Sail.BitVec.castWidth d))
      (speExtendedTail 1#1 0#1 0#1 true)
end IsaWitness.Std.LdstKit
