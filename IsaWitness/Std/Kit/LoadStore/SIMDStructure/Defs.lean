/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.LoadStore.SIMDStructureModel

@[expose] public section

/-! ASIMD access, descriptor and base setup for a multiple-structure transfer. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.MemStep IsaWitness.Std.SimdAccess IsaWitness.Std.Regime
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit

def structureOp (load : Bool) : MemOp := if load then .MemOp_LOAD else .MemOp_STORE

def structureProg (sz : StructureSize) (shape : StructureShape) (load : Bool) (rn : BitVec 5)
    (rt : Fin 32) : Prog :=
  checkAdvSimd <| BtiStep.bumps [4362, 4363, 4364] <|
    accASIMDProg (structureOp load) false (rn.toNat != 31) fun acc =>
    baseProg rn fun base => structureTransfers sz shape load base acc rt 0#64 (fun _ => speSIMDFPTail)

noncomputable def structureBodyModel (sz : StructureSize) (shape : StructureShape) (load : Bool)
    (rn : BitVec 5) (rt : Fin 32) : SailM Unit := do
  let _ ← undefined_bitvector_at (← occLabel 4362) 64
  let seed ← undefined_bitvector_at (← occLabel 4363) sz.bits
  let cursor ← undefined_int_at (← occLabel 4364) ()
  let acc ← CreateAccDescASIMD (structureOp load) false (rn.toNat != 31)
  let base ← vectorBaseModel rn
  let _ ← sourceStructureTransfers sz shape (structureOp load) base acc rt (0#64, seed, cursor)
  if ← readReg Register.SPESampleInFlight then SPESampleSIMDFPLoadStore () else pure ()

noncomputable def structureModel (sz : StructureSize) (shape : StructureShape) (load : Bool) (rn : BitVec 5)
    (rt : Fin 32) : SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  structureBodyModel sz shape load rn rt

end IsaWitness.Std.LdstKit
