/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructure.Defs
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDStructureModel

@[expose] public noncomputable section

/-! ASIMD access, descriptor and base setup for a multiple-structure transfer. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.MemStep IsaWitness.Std.SimdAccess IsaWitness.Std.Regime
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit


def structureProg (sz : StructureSize) (shape : StructureShape) (load : Bool) (rn : BitVec 5)
    (rt : Fin 32) : Prog :=
  checkAdvSimd <| BtiStep.bumps [4362, 4363, 4364] <|
    accASIMDProg (structureOp load) false (rn.toNat != 31) fun acc =>
    baseProg rn fun base =>
        structureTransfers sz shape load base acc rt 0#64 (fun _ => speSIMDFPTail)



end IsaWitness.Std.LdstKit
