/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.LoadStore.SIMDFPLoad
public import IsaWitness.Std.Kit.LoadStore.SIMDFPReads
public import IsaWitness.Std.Kit.LoadStore.SIMDFPEffects
public import IsaWitness.Std.Kit.LoadStore.SIMDFPPair

public section

/-! Exact PC-relative SIMD/FP loads. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.MemStep IsaWitness.Std.SimdAccess IsaWitness.Std.Regime IsaWitness.Std.UserView
open IsaWitness.Std.Forms.ScalarFP (ProgramEffects)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit

@[expose]
def vectorLiteralProg (size : VectorPairSize) (rt : Fin 32) (offset : BitVec 64) : Prog :=
  .peek (fun r => r._PC + offset) fun address =>
    checkFpen (accASIMDProg .MemOp_LOAD false false (loadVector size.transfer rt address))

noncomputable def vectorLiteralModel (size : VectorPairSize) (rt : Fin 32) (offset : BitVec 64) : SailM Unit := do
  let pc ← PC_read ()
  let _ ← readReg Register.PSTATE
  CheckFPEnabled64 ()
  let acc ← CreateAccDescASIMD .MemOp_LOAD false false
  loadVectorModel size.transfer rt (pc + offset) acc

end IsaWitness.Std.LdstKit
