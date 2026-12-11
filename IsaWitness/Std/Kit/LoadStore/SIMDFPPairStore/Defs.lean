/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.LoadStore.SIMDFPPair

@[expose] public section

/-! SIMD/FP pair stores capture both register values before the first memory operation. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.MemStep IsaWitness.Std.Regime
open IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit

def vectorPairExit (mode : VectorPairAddressing) (rn : BitVec 5) (address : BitVec 64) : Prog :=
  if mode.writeback then
    if rn.toNat = 31 then setSP address speSIMDFPTail else setX rn address speSIMDFPTail
  else speSIMDFPTail

noncomputable def vectorPairExitModel (mode : VectorPairAddressing) (rn : BitVec 5) (address : BitVec 64) :
    SailM Unit := do
  let _ ← (if mode.writeback then
    if rn.toNat = 31 then SP_set address else X_set rn.toNat 64 address
    else pure () : SailM Unit)
  let active ← readReg Register.SPESampleInFlight
  if active then SPESampleSIMDFPLoadStore () else pure ()

def storeVectorPair (size : VectorTransferSize) (rt rt2 : Fin 32) (address : BitVec 64)
    (acc : AccessDescriptor) (next : Prog) : Prog :=
  .peek (SimdReg.readV rt size.bits) fun first =>
  .peek (SimdReg.readV rt2 size.bits) fun second =>
  .call (fun _ => .mem (.write (BitVec.addInt address 0) size.bytes acc first)) fun _ =>
  .call (fun _ => .mem (.write (BitVec.addInt address (size.bytes : Int)) size.bytes acc second)) fun _ =>
    next

noncomputable def storeVectorPairModel (size : VectorTransferSize) (rt rt2 : Fin 32) (address : BitVec 64)
    (acc : AccessDescriptor) (next : SailM Unit) : SailM Unit := do
  let first ← V_read rt.val size.bits
  let second ← V_read rt2.val size.bits
  Mem_set (BitVec.addInt address 0) size.bytes acc first
  Mem_set (BitVec.addInt address (size.bytes : Int)) size.bytes acc second
  next

def strVectorPairProg (mode : VectorPairAddressing) (size : VectorPairSize) (rn : BitVec 5) (rt rt2 : Fin 32)
    (offset : BitVec 64) : Prog :=
  pairPrefix mode .MemOp_STORE rn (fun acc base =>
    storeVectorPair size.transfer rt rt2 (mode.accessAddress base offset) acc
      (vectorPairExit mode rn (base + offset)))

noncomputable def strVectorPairModel (mode : VectorPairAddressing) (size : VectorPairSize) (rn : BitVec 5)
    (rt rt2 : Fin 32) (offset : BitVec 64) : SailM Unit :=
  pairPrefixModel mode size .MemOp_STORE rn (fun acc base =>
    storeVectorPairModel size.transfer rt rt2 (mode.accessAddress base offset) acc
      (vectorPairExitModel mode rn (base + offset)))

end IsaWitness.Std.LdstKit
