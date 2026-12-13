/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.GprResult
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.GprResult
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.GprResult.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLength
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLength
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLengthQuery
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLengthQuery.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdVectorStore
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdVectorStore.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SveAccess.Trap
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SveAccess.Trap.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnable
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnable.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnableModel
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnableModel.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Step.Decode.Forms.Defs.ArithmeticBttCatalogue
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.AtomicMemoryBttCatalogue
public import IsaWitness.ModelIface.Step.Decode.Forms.Defs.ControlBttCatalogue
public import IsaWitness.ModelIface.Step.Decode.Forms.Defs.FpBttCatalogue
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.GprPairBttCatalogue
public import IsaWitness.ModelIface.Step.Decode.Memory.Defs.IndexedMemoryBttCatalogue
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.OrderedExclusiveBttCatalogue
public import IsaWitness.ModelIface.Step.Decode.Memory.Defs.ScalarMemoryBttCatalogue
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdPairBttCatalogue
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdSingleMemoryBttCatalogue
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdStructureBttCatalogue
public import IsaWitness.ModelIface.Step.Decode.SysReg.Defs.SystemAliasBttCatalogue
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.LdstKit IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.SimdFpPair IsaWitness.Std.Forms.SimdStructure

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

/-- Architectural conditions for the release forms at the EL0 instruction latch.
The backing predicates describe the required memory and configuration at each form's cut. -/
structure ReleaseBranchScope (context : State → Prop)
    (fpControl : Regs → Prop)
    (authConfiguration : State → Prop)
    (scalarReadBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop)
    (scalarWriteBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop)
    (atomicBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop)
    (exclusiveLoadBacking : BitVec 5 → Nat → Bool → State → Prop)
    (exclusiveStoreBacking : BitVec 5 → Nat → Bool → Bool → State → Prop)
    (gprPairReadBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop)
    (gprPairWriteBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop)
    (gprSignedPairBacking : BitVec 64 → AccessDescriptor → State → Prop)
    (simdPairLoadBacking : Form → State → VectorPairAddressing → BitVec 5 → BitVec 5 → BitVec 5 →
      BitVec 7 → BitVec 2 → Prop)
    (simdPairStoreBacking : Form → State → VectorPairAddressing → BitVec 5 → BitVec 5 → BitVec 7 →
      BitVec 2 → Prop)
    (simdSignedBacking : Form → State → VectorImmediateMode → Bool → BitVec 5 → BitVec 64 →
      Option VectorTransferSize → Prop)
    (simdRegisterBacking : Form → State → Bool → BitVec 5 → BitVec 5 → BitVec 3 → BitVec 1 →
      Option VectorTransferSize → Prop)
    (simdReadBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop)
    (simdStoreBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop)
    (simdMultipleStructureBacking : Form → List Nat → State → Bool → BitVec 5 → Option (BitVec 5) →
      StructureSize → Option StructureShape → Prop)
    (simdSingleStructureBacking : Form → List Nat → State → (load : Bool) → BitVec 5 →
      Option (BitVec 5) → Option (SingleStructureFormat load) → Prop)
    (simdStructureReachable : Bool → StructureSize → BitVec 64 → Nat → AccessDescriptor →
      State → State → Prop) : Prop where
  cntd : ∀ (real : Type) [SailReal real] (x : Forms.Sve.Cntd.Fields) (s : State),
    UserReady Forms.Sve.Cntd.form s → StepReady s → ThisInstrA64 s.regs → context s →
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.Sve.Cntd.encode x)) s
  bti : BranchBtiScope context
  simdAccess : BranchAdvSimdScope context
  fpAccess : BranchFpAccessScope context
  fpExceptions : FpExceptionEdges fpControl
  fpExceptionScope : BranchFpExceptionScope context fpControl
  gcsDisabled : ∀ s, context s → featureAt s.regs .FEAT_GCS = false
  systemRegister : BranchSystemAccessScope context
  systemException : SystemExceptionBranchScope context
  systemAlias : SystemAliasBranchScope context authConfiguration
  scalarMemory : ScalarMemoryBranchScope context scalarReadBacking scalarWriteBacking
  indexedMemory : IndexedMemoryBranchScope context scalarReadBacking scalarWriteBacking
  orderedMemory : OrderedMemoryBranchScope context scalarReadBacking scalarWriteBacking
  atomicMemory : AtomicMemoryBranchScope context atomicBacking
  exclusiveMemory : ExclusiveMemoryBranchScope context exclusiveLoadBacking exclusiveStoreBacking
  gprPair : GprPairBranchScope context gprPairReadBacking gprPairWriteBacking gprSignedPairBacking
  simdPair : SimdPairBranchScope context simdPairLoadBacking simdPairStoreBacking
  simdSingleMemory : SimdSingleMemoryBranchScope context simdSignedBacking simdRegisterBacking
    simdReadBacking simdStoreBacking
  simdStructure : SimdStructureBranchScope context simdMultipleStructureBacking
    simdSingleStructureBacking simdStructureReachable

variable {context : State → Prop}
    {fpControl : Regs → Prop}
    {authConfiguration : State → Prop}
    {scalarReadBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop}
    {scalarWriteBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop}
    {atomicBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop}
    {exclusiveLoadBacking : BitVec 5 → Nat → Bool → State → Prop}
    {exclusiveStoreBacking : BitVec 5 → Nat → Bool → Bool → State → Prop}
    {gprPairReadBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop}
    {gprPairWriteBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop}
    {gprSignedPairBacking : BitVec 64 → AccessDescriptor → State → Prop}
    {simdPairLoadBacking : Form → State → VectorPairAddressing → BitVec 5 → BitVec 5 → BitVec 5 →
      BitVec 7 → BitVec 2 → Prop}
    {simdPairStoreBacking : Form → State → VectorPairAddressing → BitVec 5 → BitVec 5 → BitVec 7 →
      BitVec 2 → Prop}
    {simdSignedBacking : Form → State → VectorImmediateMode → Bool → BitVec 5 → BitVec 64 →
      Option VectorTransferSize → Prop}
    {simdRegisterBacking : Form → State → Bool → BitVec 5 → BitVec 5 → BitVec 3 → BitVec 1 →
      Option VectorTransferSize → Prop}
    {simdReadBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop}
    {simdStoreBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop}
    {simdMultipleStructureBacking : Form → List Nat → State → Bool → BitVec 5 → Option (BitVec 5) →
      StructureSize → Option StructureShape → Prop}
    {simdSingleStructureBacking : Form → List Nat → State → (load : Bool) → BitVec 5 →
      Option (BitVec 5) → Option (SingleStructureFormat load) → Prop}
    {simdStructureReachable : Bool → StructureSize → BitVec 64 → Nat → AccessDescriptor →
      State → State → Prop}

/-- The SVE count has no operand-specific branch precondition. -/
@[expose] def cntdBranchForms (keeps : ∀ (real : Type) [SailReal real]
    (x : Forms.Sve.Cntd.Fields) (s : State), UserReady Forms.Sve.Cntd.form s →
    StepReady s → ThisInstrA64 s.regs → context s →
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.Sve.Cntd.encode x)) s) :
    List (BranchDecodeForm context) :=
  [scopedBranchForm Forms.Sve.Cntd.form Forms.Sve.Cntd.encode (fun _ _ => True)
    (fun real _ x s ready step enc matched _ => keeps real x s ready step enc matched)]

/-- All release forms in catalogue order. -/
@[expose] def releaseBranchForms (scope : ReleaseBranchScope context
      fpControl authConfiguration scalarReadBacking scalarWriteBacking atomicBacking
      exclusiveLoadBacking exclusiveStoreBacking gprPairReadBacking gprPairWriteBacking
          gprSignedPairBacking
      simdPairLoadBacking simdPairStoreBacking simdSignedBacking simdRegisterBacking simdReadBacking
          simdStoreBacking
      simdMultipleStructureBacking simdSingleStructureBacking simdStructureReachable) :
    List (BranchDecodeForm context) :=
  systemRegisterBranchForms scope.bti scope.systemRegister ++
  indexedPairBranchForms scope.gprPair ++
  fpConversionBranchForms scope.bti scope.fpAccess scope.fpExceptions scope.fpExceptionScope ++
  atomicMemoryBranchForms scope.atomicMemory ++
  exclusiveMemoryBranchForms scope.exclusiveMemory ++
  simdStructureBranchForms scope.simdStructure ++
  simdPairBranchForms scope.simdPair ++
  simdSingleMemoryBranchForms scope.simdSingleMemory ++
  orderedMemoryBranchForms scope.orderedMemory ++
  offsetPairBranchForms scope.gprPair ++
  exceptionBranchForms scope.systemException ++
  indexedMemoryBranchForms scope.indexedMemory ++
  branchInstructionForms scope.bti scope.gcsDisabled ++
  aliasBranchForms scope.systemAlias ++
  scalarMemoryBranchForms scope.scalarMemory ++
  fpArithmeticBranchForms scope.bti scope.fpAccess scope.fpExceptions scope.fpExceptionScope ++
  arithmeticBranchForms scope.bti scope.simdAccess ++ cntdBranchForms scope.cntd

set_option maxRecDepth 3000 in
set_option maxHeartbeats 2000000 in
theorem releaseBranchForms_length (scope : ReleaseBranchScope context
      fpControl authConfiguration scalarReadBacking scalarWriteBacking atomicBacking
      exclusiveLoadBacking exclusiveStoreBacking gprPairReadBacking gprPairWriteBacking
          gprSignedPairBacking
      simdPairLoadBacking simdPairStoreBacking simdSignedBacking simdRegisterBacking simdReadBacking
          simdStoreBacking
      simdMultipleStructureBacking simdSingleStructureBacking simdStructureReachable) :
    (releaseBranchForms scope).length = 236 := by
  have systemRegisters : (systemRegisterBranchForms scope.bti scope.systemRegister).length = 3 :=
    rfl
  have indexedPairs : (indexedPairBranchForms scope.gprPair).length = 5 := rfl
  have fpConversions :
      (fpConversionBranchForms scope.bti scope.fpAccess scope.fpExceptions scope.fpExceptionScope).length = 9 :=
    rfl
  have atomic : (atomicMemoryBranchForms scope.atomicMemory).length = 6 := rfl
  have exclusive : (exclusiveMemoryBranchForms scope.exclusiveMemory).length = 4 := rfl
  have simdStructures : (simdStructureBranchForms scope.simdStructure).length = 6 := rfl
  have simdPairs : (simdPairBranchForms scope.simdPair).length = 5 := rfl
  have simdSingles : (simdSingleMemoryBranchForms scope.simdSingleMemory).length = 10 := rfl
  have ordered : (orderedMemoryBranchForms scope.orderedMemory).length = 4 := rfl
  have offsetPairs : (offsetPairBranchForms scope.gprPair).length = 2 := rfl
  have exceptions : (exceptionBranchForms scope.systemException).length = 4 := rfl
  have indexed : (indexedMemoryBranchForms scope.indexedMemory).length = 17 := rfl
  have branches : (branchInstructionForms scope.bti scope.gcsDisabled).length = 10 := rfl
  have aliases : (aliasBranchForms scope.systemAlias).length = 5 := rfl
  have scalar : (scalarMemoryBranchForms scope.scalarMemory).length = 26 := rfl
  have fpArithmetic :
      (fpArithmeticBranchForms scope.bti scope.fpAccess scope.fpExceptions scope.fpExceptionScope).length = 10 :=
    rfl
  have arithmetic : (arithmeticBranchForms scope.bti scope.simdAccess).length = 109 := rfl
  have cntd : (cntdBranchForms scope.cntd).length = 1 := rfl
  simp only [releaseBranchForms, List.length_append, systemRegisters, indexedPairs, fpConversions,
    atomic, exclusive, simdStructures, simdPairs, simdSingles, ordered, offsetPairs, exceptions,
    indexed, branches, aliases, scalar, fpArithmetic, arithmetic, cntd]

/-- The complete release catalogue and the decode-execute guarantee for its selected form. -/
theorem releaseBranchEvidence (scope : ReleaseBranchScope context
      fpControl authConfiguration scalarReadBacking scalarWriteBacking atomicBacking
      exclusiveLoadBacking exclusiveStoreBacking gprPairReadBacking gprPairWriteBacking
          gprSignedPairBacking
      simdPairLoadBacking simdPairStoreBacking simdSignedBacking simdRegisterBacking simdReadBacking
          simdStoreBacking
      simdMultipleStructureBacking simdSingleStructureBacking simdStructureReachable) :
    (releaseBranchForms scope).length = 236 ∧
    ∀ (real : Type) [SailReal real] [SailReal.Laws real] (s : State), StepReady s →
      ThisInstrA64 s.regs → branchDecodeSelected (releaseBranchForms scope) s →
      KeepsBtt (__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)) s :=
  ⟨releaseBranchForms_length scope,
    fun _ _ _ s step encoding selected => selectedDecodeKeepsBtt s step encoding selected⟩


end IsaWitness.Std.UserView.Decode
end
