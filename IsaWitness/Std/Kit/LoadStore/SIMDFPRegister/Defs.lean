/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.Std.Kit.AddSubExtend.Extend.Defs
public import IsaWitness.Std.Kit.LoadStore.SIMDFPReads
public import IsaWitness.Std.Kit.LoadStore.SIMDFPEffects

public section

/-! Register-offset SIMD/FP transfers use the frozen ExtendReg before checking FP access. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.MemStep IsaWitness.Std.SimdAccess IsaWitness.Std.UserView IsaWitness.Std.Regime
open IsaWitness.Std.Forms.AddSubShift (rd64 rd64_agree readsList)
open IsaWitness.Std.Forms.ScalarFP (ProgramEffects)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit

@[expose]
def registerShift (size : VectorTransferSize) (scaled : Bool) : Nat := if scaled then size.scale else 0

@[expose]
def registerMemOp (load : Bool) : MemOp := if load then .MemOp_LOAD else .MemOp_STORE

@[expose]
def registerVectorProg (size : VectorTransferSize) (load : Bool) (rn rm : BitVec 5) (rt : Fin 32)
    (ext : ExtendType) (scaled : Bool) : Prog :=
  .peek (fun r => Forms.AddSubExtend.regValue ext (registerShift size scaled) (rd64 rm r)) fun offset =>
    BtiStep.bumps Forms.AddSubExtend.extendSites <| vectorImmediatePrefix 4578 4579 (registerMemOp load) rn true
      (fun acc base =>
        if load then loadVector size rt (base + offset) acc else storeVector size rt (base + offset) acc)

noncomputable def registerVectorModel (size : VectorTransferSize) (load : Bool) (rn rm : BitVec 5) (rt : Fin 32)
    (ext : ExtendType) (scaled : Bool) : SailM Unit := do
  let offset ← ExtendReg rm.toNat ext (registerShift size scaled) 64
  vectorImmediatePrefixModel size 4578 4579 (registerMemOp load) rn true (fun acc base =>
    if load then loadVectorModel size rt (base + offset) acc
    else (do
      let value ← V_read rt.val size.bits
      Mem_set (base + offset) size.bytes acc value
      let active ← readReg Register.SPESampleInFlight
      if active then SPESampleSIMDFPLoadStore () else pure ()))

end IsaWitness.Std.LdstKit
