/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdStructureBttCatalogue
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdStructureBttCatalogue
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdStructureNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdStructureSingleNoME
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
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.RmwFrame
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.RangeTransfer
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.RangeTransfer.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDFP
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFP
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFP.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPPair.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPPairLoad.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPPairStore.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDStructure
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructure.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDStructureLane
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructureLane
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructureLoop.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructureModel
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Sequence
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Sequence
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescASIMD
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.GcsPush
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamASIMD
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescASIMD
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.GcsPush
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Core.Tools.Pilot.DemandedProjection
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.ExceptLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.FiniteControl
public import IsaWitness.ModelIface.Core.Tools.Pilot.InvariantLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.Log
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopFrame
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.RangeFold
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.RangeFold.Defs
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
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.BtiEffects
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.BtiEffects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureGate.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.PairFrames
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPEffects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPPairEffects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructureAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructurePost.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ScalarFP.EffectBounds
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ScalarFP.EffectBounds.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorResult
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorResult.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDSingleStructure.Defs
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarImmediateMemoryBtt
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdStructureNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdStructureSingleNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView IsaWitness.Std.Regime
open IsaWitness.Std.SimdAccess IsaWitness.Std.UserView.Btt IsaWitness.Std.Forms.SimdStructure
open IsaWitness.Std.Mem
namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {context : State → Prop}
    {multipleBacking : Form → List Nat → State → Bool → BitVec 5 → Option (BitVec 5) →
      StructureSize → Option StructureShape → Prop}
    {singleBacking : Form → List Nat → State → (load : Bool) → BitVec 5 →
      Option (BitVec 5) → Option (SingleStructureFormat load) → Prop}
    {reachable : Bool → StructureSize → BitVec 64 → Nat → AccessDescriptor → State → State → Prop}

private theorem multipleStructure_branch_noME {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {model : F → SailM Unit} {sites : List Nat}
    (execution : SimdStructureBranchScope context multipleBacking singleBacking reachable)
    (dispatch : BtiStep.DecodeEq encode model form.seeIndex sites) (x : F) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (configured : context s)
    (load : Bool) (rn : BitVec 5) (post : Option (BitVec 5)) (sz : StructureSize)
        (format : Option StructureShape)
    (rt : Fin 32)
    (program : ∀ t, MemStep.MemReady t → model x t =
     (checkedMultipleStructureProgram load sz format rn post rt).run t)
    (backing : multipleBacking form sites s load rn post sz format) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  have bti := execution.bti sites s ready off encoding configured
  refine noME_a64_bti dispatch x s ready off ?_ ((takenBtiEdge_iff _).1 bti)
  let decoded := loadDecodeState form sites s
  refine outcomes_of_eq (program decoded (MemStep.memReady_decode _ _ (MemStep.memReady_of ready)))
      ?_
  unfold checkedMultipleStructureProgram
  cases width : format with
  | none => exact undefinedProgram_noME decoded
  | some shape =>
    apply structureBase_noME _ load rn _ _ decoded (ReadyBtiStep.preparedConfig ready _ _)
      (execution.access sites s ready off encoding configured)
      (execution.stack sites [4362, 4363, 4364] s rn ready off encoding configured)
    intro t base before enabled selected
    let acc := structureAccessDescriptor [4362, 4363, 4364] load (structureTag rn post) t
    let count := shape.repeats * (sz.elements * shape.registers)
    exact structureTransfers_noME sz shape load base acc rt (structureExitProg rn post base) before
      (reachable load sz base count acc before) (execution.initial load sz base count acc before)
      (execution.multipleLanes sites s ready off encoding configured load rn post sz format backing
        shape t base before width enabled selected)
      execution.vectorFrame
      (fun addr state _ => structureExit_returns rn post base addr state)

open Ld1 in
private theorem ld1Structure_branch_noME {real : Type} [SailReal real]
    (execution : SimdStructureBranchScope context multipleBacking singleBacking reachable)
    (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (configured : context s)
    (backing : multipleBacking form [7] s true x.rn none (memorySize x.q x.size) (operands x)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine multipleStructure_branch_noME execution decode_eq x s ready off encoding configured true
      x.rn none
    (memorySize x.q x.size) (operands x) (target x.rt) ?_ backing
  intro t mem
  rw [program_run x t mem]
  cases h : operands x <;> simp only [program, multipleProg, checkedMultipleStructureProgram, h] <;>
      rfl

open Ld2 in
private theorem ld2Structure_branch_noME {real : Type} [SailReal real]
    (execution : SimdStructureBranchScope context multipleBacking singleBacking reachable)
    (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (configured : context s)
    (backing : multipleBacking form [7] s true x.rn none (memorySize x.q x.size) (operands x)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine multipleStructure_branch_noME execution decode_eq x s ready off encoding configured true
      x.rn none
    (memorySize x.q x.size) (operands x) (target x.rt) ?_ backing
  intro t mem
  rw [program_run x t mem]
  cases h : operands x <;> simp only [program, multipleProg, checkedMultipleStructureProgram, h] <;>
      rfl

open St1 in
private theorem st1Structure_branch_noME {real : Type} [SailReal real]
    (execution : SimdStructureBranchScope context multipleBacking singleBacking reachable)
    (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (configured : context s)
    (backing : multipleBacking form [7] s false x.rn none (memorySize x.q x.size) (operands x)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine multipleStructure_branch_noME execution decode_eq x s ready off encoding configured false
      x.rn none
    (memorySize x.q x.size) (operands x) (target x.rt) ?_ backing
  intro t mem
  rw [program_run x t mem]
  cases h : operands x <;> simp only [program, multipleProg, checkedMultipleStructureProgram, h] <;>
      rfl

open Ld1MultiplePost in
private theorem ld1StructurePost_branch_noME {real : Type} [SailReal real]
    (execution : SimdStructureBranchScope context multipleBacking singleBacking reachable)
    (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (configured : context s)
    (backing : multipleBacking form [] s true x.rn (some x.rm) (memorySize x.q x.size) (operands x))
        :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine multipleStructure_branch_noME execution decode_eq x s ready off encoding configured true
      x.rn (some x.rm)
    (memorySize x.q x.size) (operands x) (target x.rt) ?_ backing
  intro t mem
  rw [program_run x t mem]
  cases h : operands x <;> simp only [program, checkedMultipleStructureProgram, h] <;> rfl

private theorem singleStructure_branch_noME {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {model : F → SailM Unit} {sites : List Nat}
    (execution : SimdStructureBranchScope context multipleBacking singleBacking reachable)
    (dispatch : BtiStep.DecodeEq encode model form.seeIndex sites) (x : F) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (configured : context s) (load : Bool) (format : Option (SingleStructureFormat load))
    (rn : BitVec 5) (post : Option (BitVec 5)) (rt : Fin 32)
    (program : ∀ t, MemStep.MemReady t → model x t =
     (checkedSingleStructureProgram load format rn post rt).run t)
    (backing : singleBacking form sites s load rn post format) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  have bti := execution.bti sites s ready off encoding configured
  refine noME_a64_bti dispatch x s ready off ?_ ((takenBtiEdge_iff _).1 bti)
  let decoded := loadDecodeState form sites s
  refine outcomes_of_eq (program decoded (MemStep.memReady_decode _ _ (MemStep.memReady_of ready)))
      ?_
  unfold checkedSingleStructureProgram
  cases valid : format with
  | none => exact undefinedProgram_noME decoded
  | some shape =>
    unfold singleStructureProg
    apply structureBase_noME _ load rn _ _ decoded (ReadyBtiStep.preparedConfig ready _ _)
      (execution.access sites s ready off encoding configured)
      (execution.stack sites [4335, 4336, 4337] s rn ready off encoding configured)
    intro t base before enabled selected
    let acc := structureAccessDescriptor [4335, 4336, 4337] load (structureTag rn post) t
    exact singleStructureTransfer_noME load shape rt base acc (structureExitProg rn post base)
        before
      (execution.singleLanes sites s ready off encoding configured load rn post format rt backing
        shape t base before valid enabled selected)
      (structureExit_returns rn post base)

open Ld1Lane in
private theorem ld1Lane_branch_noME {real : Type} [SailReal real]
    (execution : SimdStructureBranchScope context multipleBacking singleBacking reachable)
    (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (configured : context s)
    (backing : singleBacking form [7, 4338] s true x.rn none (operands x)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine singleStructure_branch_noME execution decode_eq x s ready off encoding configured true
      (operands x)
    x.rn none (target x.rt) ?_ backing
  intro t mem
  rw [program_run x t mem]
  cases valid : operands x <;> simp only [program, checkedSingleStructureProgram, valid]

open St1LanePost in
private theorem st1LanePost_branch_noME {real : Type} [SailReal real]
    (execution : SimdStructureBranchScope context multipleBacking singleBacking reachable)
    (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (configured : context s)
    (backing : singleBacking form [4355] s false x.rn (some x.rm) (operands x)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine singleStructure_branch_noME execution decode_eq x s ready off encoding configured false
      (operands x)
    x.rn (some x.rm) (target x.rt) ?_ backing
  intro t mem
  rw [program_run x t mem]
  cases valid : operands x <;> simp only [program, checkedSingleStructureProgram, valid]

/-- Structure loads and stores exclude internal model errors over the reachable lane states. -/
theorem simdStructureForms_noModelError
    (execution : SimdStructureBranchScope context multipleBacking singleBacking reachable) :
    ∀ row ∈ simdStructureBranchForms execution, row.NoModelError := by
  unfold simdStructureBranchForms
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ld1Structure_branch_noME (real := real) execution x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ld2Structure_branch_noME (real := real) execution x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact st1Structure_branch_noME (real := real) execution x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ld1StructurePost_branch_noME (real := real) execution x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ld1Lane_branch_noME (real := real) execution x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact st1LanePost_branch_noME (real := real) execution x s ready off latch cfg backing) ?_
  intro row present
  exact (List.not_mem_nil present).elim

end IsaWitness.Std.UserView.Decode
end
