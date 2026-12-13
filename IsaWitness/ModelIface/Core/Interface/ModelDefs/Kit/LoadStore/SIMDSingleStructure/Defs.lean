/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.UserView.ReadOk
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Form
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.GcsPush
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Sequence
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFP
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnable.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnableModel.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLength
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLengthQuery.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdVectorStore.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamASIMD
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescASIMD
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFP.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPPair.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPPairStore.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPPairLoad.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureGate.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorResult.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.BtiEffects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ScalarFP.EffectBounds.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPEffects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPPairEffects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructureModel
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructureLane
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.RangeFold.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.RangeTransfer.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructureLoop.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructure.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructureAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10
`IsaWitness.Std.Kit.LoadStore.SIMDSingleStructure.Defs` that ModelFacts statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.LdstKit
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem IsaWitness.Std.MemStep IsaWitness.Std.SimdAccess
    IsaWitness.Std.Regime
open IsaWitness.Std.Forms.ScalarFP (ProgramEffects)
open IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
inductive SingleStructureFormat : Bool → Type where
  | lane {load : Bool} (width : StructureLaneSize) (index : Fin (StructureSize.elements ⟨true,
      width⟩)) :
      SingleStructureFormat load
  | replicate (size : StructureSize) : SingleStructureFormat true

def repeatedLane (sz : StructureSize) (v : BitVec sz.lane.bits) : BitVec sz.bits :=
  Sail.BitVec.castWidth (BitVec.replicateBits v sz.elements)

noncomputable def replicateModel (sz : StructureSize) (rt : Fin 32) (addr : BitVec 64)
    (acc : AccessDescriptor) : SailM Unit := do
  let lane ← Mem_read addr sz.lane.bytes acc
  V_set rt.val sz.bits (repeatedLane sz lane)

noncomputable def laneTransferModel (sz : StructureSize) (load : Bool) (e : Int)
    (rt : Fin 32) (addr : BitVec 64) (acc : AccessDescriptor) : SailM (BitVec 128) :=
  let full : StructureSize := ⟨true, sz.lane⟩
  if load then loadStructureLaneModel full e rt.val addr acc
  else storeStructureLaneModel full e rt.val addr acc

noncomputable def transferModel (load : Bool) (format : SingleStructureFormat load) (rt : Fin 32)
    (base : BitVec 64) (acc : AccessDescriptor) : SailM (BitVec 64) :=
  match format with
  | .lane width index => do
    let _ ← laneTransferModel ⟨true, width⟩ load index.val rt base acc
    pure (BitVec.ofNat 64 width.bytes)
  | .replicate sz => do
    replicateModel sz rt base acc
    pure (BitVec.ofNat 64 sz.lane.bytes)

def formatLane {load : Bool} (f : SingleStructureFormat load) : StructureLaneSize :=
  match f with | .lane width _ => width | .replicate sz => sz.lane

noncomputable def singleBody (load : Bool) (format : SingleStructureFormat load) (rn : BitVec 5)
    (post : Option (BitVec 5)) (rt : Fin 32) : SailM Unit := do
  let _ ← undefined_bitvector_at (← occLabel 4335) 64
  let _ ← undefined_bitvector_at (← occLabel 4336) 128
  let _ ← undefined_bitvector_at (← occLabel 4337) (formatLane format).bits
  let acc ← CreateAccDescASIMD (structureOp load) false (structureTag rn post)
  let base ← vectorBaseModel rn
  let stride ← transferModel load format rt base acc
  structureExitModel rn post base stride

noncomputable def singleStructureModel (load : Bool) (format : SingleStructureFormat load) (rn :
    BitVec 5)
    (post : Option (BitVec 5)) (rt : Fin 32) : SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  singleBody load format rn post rt

noncomputable def singleRawModel (quad load : Bool) (format : SingleStructureFormat load) (rn :
    BitVec 5)
    (post : Option (BitVec 5)) (rt : Fin 32) (unused ignoredIndex : Int) : SailM Unit :=
  let m := post.elim unused (fun rm => (rm.toNat : Int))
  let tagged := structureTag rn post
  match format with
  | .lane width index =>
    let sz : StructureSize := ⟨quad, width⟩
    execute_aarch64_instrs_memory_vector_single_no_wb sz.bits width.bits index.val m (structureOp
        load)
      rn.toNat false false 1 rt.val tagged post.isSome
  | .replicate sz =>
    execute_aarch64_instrs_memory_vector_single_no_wb sz.bits sz.lane.bits ignoredIndex m
      (structureOp load) rn.toNat false true 1 rt.val tagged post.isSome

end IsaWitness.Std.LdstKit
