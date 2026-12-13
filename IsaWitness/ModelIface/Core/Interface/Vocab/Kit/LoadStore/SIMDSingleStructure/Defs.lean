/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDSingleStructure.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.LoadStore.SIMDStructureAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.LoadStore.SIMDStructureLane

@[expose] public noncomputable section

/-! Vocabulary moved from Core.P `Kit.LoadStore.SIMDSingleStructure.Defs` with the same names (D821/D822/D825):
shared by Core.P and Step. -/
open IsaWitness.Std.SimdAccess
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem IsaWitness.Std.MemStep
open IsaWitness.Std.Forms.ScalarFP (ProgramEffects)
open IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.Std.LdstKit
def replicateProg (sz : StructureSize) (rt : Fin 32) (addr : BitVec 64)
    (acc : AccessDescriptor) (next : Prog) : Prog :=
  .call (fun _ => .mem (.read addr sz.lane.bytes acc)) fun lane =>
    (SimdReg.writeV rt (fun _ => repeatedLane sz lane)).thenProg next
end IsaWitness.Std.LdstKit

namespace IsaWitness.Std.LdstKit
def transferProg (load : Bool) (format : SingleStructureFormat load) (rt : Fin 32)
    (base : BitVec 64) (acc : AccessDescriptor) (finish : BitVec 64 → Prog) : Prog :=
  match format with
  | .lane width index =>
    let full : StructureSize := ⟨true, width⟩
    let rest := finish (BitVec.ofNat 64 width.bytes)
    if load then loadStructureLane full index.val rt base acc rest
    else storeStructureLane full index.val rt base acc rest
  | .replicate sz => replicateProg sz rt base acc (finish (BitVec.ofNat 64 sz.lane.bytes))
end IsaWitness.Std.LdstKit

namespace IsaWitness.Std.LdstKit
def singleStructureProg (load : Bool) (format : SingleStructureFormat load) (rn : BitVec 5)
    (post : Option (BitVec 5)) (rt : Fin 32) : Prog :=
  structureBaseProg [4335, 4336, 4337] load rn (structureTag rn post) (fun acc base =>
    transferProg load format rt base acc (structureExitProg rn post base))
end IsaWitness.Std.LdstKit
