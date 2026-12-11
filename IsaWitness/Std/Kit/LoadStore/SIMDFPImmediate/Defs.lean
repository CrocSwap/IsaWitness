/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.LoadStore.SIMDFPPairStore
public import IsaWitness.Std.Kit.LoadStore.SIMDFPPairFrames
public import IsaWitness.Std.Kit.LoadStore.SIMDFPVectorWriteFrame

@[expose] public section

/-! Signed-immediate SIMD/FP addressing, transfer and writeback. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.MemStep IsaWitness.Std.UserView
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit

inductive VectorImmediateMode where
  | unscaled | preIndexed | postIndexed

def VectorImmediateMode.addressing : VectorImmediateMode → VectorPairAddressing
  | .unscaled => .offset
  | .preIndexed => .preIndexed
  | .postIndexed => .postIndexed

def VectorImmediateMode.first : VectorImmediateMode → Nat
  | .unscaled => 4612
  | _ => 4460

def VectorImmediateMode.second : VectorImmediateMode → Nat
  | .unscaled => 4613
  | _ => 4461

def VectorImmediateMode.tag (mode : VectorImmediateMode) (rn : BitVec 5) : Bool :=
  mode.addressing.writeback || rn.toNat != 31

noncomputable def storeVectorThenModel (size : VectorTransferSize) (rt : Fin 32) (address : BitVec 64)
    (acc : AccessDescriptor) (m : SailM Unit) : SailM Unit := do
  let v ← V_read rt.val size.bits
  Mem_set address size.bytes acc v
  m

noncomputable def loadVectorThenModel (size : VectorTransferSize) (rt : Fin 32) (address : BitVec 64)
    (acc : AccessDescriptor) (m : SailM Unit) : SailM Unit := do
  let v ← Mem_read address size.bytes acc
  V_set rt.val size.bits v
  m

def signedVectorProg (mode : VectorImmediateMode) (size : VectorTransferSize) (load : Bool) (rn : BitVec 5)
    (rt : Fin 32) (offset : BitVec 64) : Prog :=
  vectorImmediatePrefix mode.first mode.second (if load then .MemOp_LOAD else .MemOp_STORE) rn (mode.tag rn)
    (fun acc base =>
      let transfer := mode.addressing.accessAddress base offset
      let tail := vectorPairExit mode.addressing rn (base + offset)
      if load then loadVectorThen size rt transfer acc tail else storeVectorThen size rt transfer acc tail)

noncomputable def signedVectorModel (mode : VectorImmediateMode) (size : VectorTransferSize) (load : Bool)
    (rn : BitVec 5) (rt : Fin 32) (offset : BitVec 64) : SailM Unit :=
  vectorImmediatePrefixModel size mode.first mode.second (if load then .MemOp_LOAD else .MemOp_STORE) rn (mode.tag rn)
    (fun acc base =>
      let transfer := mode.addressing.accessAddress base offset
      let tail := vectorPairExitModel mode.addressing rn (base + offset)
      if load then loadVectorThenModel size rt transfer acc tail else storeVectorThenModel size rt transfer acc tail)

noncomputable def frozenSignedVector (mode : VectorImmediateMode) (size : VectorTransferSize) (load : Bool)
    (rn : BitVec 5) (rt : Fin 32) (offset : BitVec 64) : SailM Unit :=
  let execute := match mode with
    | .unscaled => execute_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal
    | _ => execute_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx
  execute size.bits (if load then .MemOp_LOAD else .MemOp_STORE) rn.toNat false offset
    mode.addressing.postIndex rt.val (mode.tag rn) mode.addressing.writeback

end IsaWitness.Std.LdstKit
