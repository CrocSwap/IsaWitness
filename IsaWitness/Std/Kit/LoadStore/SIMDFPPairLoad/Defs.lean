/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.LoadStore.SIMDFPPairStore
public import IsaWitness.Std.Kit.LoadStore.SIMDFPVectorWriteFrame

@[expose] public section

/-! Exact data access and register updates for the SIMD/FP pair load. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.MemStep IsaWitness.Std.UserView IsaWitness.Std.Regime
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit

def readVectorPair (size : VectorTransferSize) (address : BitVec 64) (acc : AccessDescriptor)
    (k : BitVec size.bits → BitVec size.bits → Prog) : Prog :=
  .call (fun _ => .mem (.read (BitVec.addInt address 0) size.bytes acc)) fun left =>
  .call (fun _ => .mem (.read (BitVec.addInt address (size.bytes : Int)) size.bytes acc)) fun right =>
    k left right

noncomputable def readVectorPairModel (size : VectorTransferSize) (address : BitVec 64)
    (acc : AccessDescriptor) (k : BitVec size.bits → BitVec size.bits → SailM Unit) : SailM Unit := do
  let left ← Mem_read (BitVec.addInt address 0) size.bytes acc
  let right ← Mem_read (BitVec.addInt address (size.bytes : Int)) size.bytes acc
  k left right

def pairUnknown (size : VectorTransferSize) (unknown : Bool) (left right : BitVec size.bits)
    (k : BitVec size.bits → BitVec size.bits → Prog) : Prog :=
  if unknown then
    .choose 6 (.bits size.bits) (fun v => .choose 6 (.bits size.bits) (k v))
  else k left right

noncomputable def pairUnknownModel (size : VectorTransferSize) (unknown : Bool) (left right : BitVec size.bits)
    (k : BitVec size.bits → BitVec size.bits → SailM Unit) : SailM Unit := do
  if unknown then
    let v ← __UNKNOWN_bits size.bits
    let w ← __UNKNOWN_bits size.bits
    k v w
  else k left right

def writeVectorPair (rt rt2 : Fin 32) {bits : Nat} (v w : BitVec bits) (next : Prog) : Prog :=
  (SimdReg.writeV rt (fun _ => v)).thenProg ((SimdReg.writeV rt2 (fun _ => w)).thenProg next)

noncomputable def writeVectorPairModel (rt rt2 : Fin 32) {bits : Nat} (v w : BitVec bits) (next : SailM Unit) :
    SailM Unit := do
  V_set rt.val bits v
  V_set rt2.val bits w
  next

def ldrVectorPairProg (mode : VectorPairAddressing) (size : VectorPairSize) (rn : BitVec 5) (rt rt2 : Fin 32)
    (offset : BitVec 64) (unknown : Bool) : Prog :=
  pairPrefix mode .MemOp_LOAD rn (fun acc base =>
    readVectorPair size.transfer (mode.accessAddress base offset) acc (fun left right =>
    pairUnknown size.transfer unknown left right (fun v w =>
    writeVectorPair rt rt2 v w (vectorPairExit mode rn (base + offset)))))

noncomputable def ldrVectorPairModel (mode : VectorPairAddressing) (size : VectorPairSize) (rn : BitVec 5)
    (rt rt2 : Fin 32) (offset : BitVec 64) (unknown : Bool) : SailM Unit :=
  pairPrefixModel mode size .MemOp_LOAD rn (fun acc base =>
    readVectorPairModel size.transfer (mode.accessAddress base offset) acc (fun left right =>
    pairUnknownModel size.transfer unknown left right (fun v w =>
    writeVectorPairModel rt rt2 v w (vectorPairExitModel mode rn (base + offset)))))

end IsaWitness.Std.LdstKit
