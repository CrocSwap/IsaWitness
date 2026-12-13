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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.BtiEffects
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.BtiEffects.Defs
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
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureGate.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.PairFrames
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDFP
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFP
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFP.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPEffects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPPair.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPPairEffects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPPairLoad.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPPairStore.Defs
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ScalarFP.EffectBounds
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ScalarFP.EffectBounds.Defs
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorResult
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorResult.Defs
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.RangeTransfer
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.RangeTransfer.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDStructure
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructure.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDStructureLane
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructureLane
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructureLoop.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructureModel
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.RangeFold
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.RangeFold.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubExtend.Extend.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructureAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructurePost.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDSingleStructure.Defs
public import IsaWitness.ModelIface.Step.ProjectedForm
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! Per-form projection theorems. Generated by `scripts/gen_projections.py`. -/

open IsaWitness.Std.UserView
set_option autoImplicit false

theorem IsaWitness.Std.Forms.SimdFpImmediate.LdrPost.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdFpImmediate.LdrPost.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdFpImmediate.LdrPost.witness.spec
      IsaWitness.Std.Forms.SimdFpImmediate.LdrPost.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdFpImmediate.LdrPre.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdFpImmediate.LdrPre.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdFpImmediate.LdrPre.witness.spec
      IsaWitness.Std.Forms.SimdFpImmediate.LdrPre.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdFpImmediate.Ldur.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdFpImmediate.Ldur.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdFpImmediate.Ldur.witness.spec
      IsaWitness.Std.Forms.SimdFpImmediate.Ldur.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdFpImmediate.StrPost.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdFpImmediate.StrPost.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdFpImmediate.StrPost.witness.spec
      IsaWitness.Std.Forms.SimdFpImmediate.StrPost.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdFpImmediate.StrPre.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdFpImmediate.StrPre.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdFpImmediate.StrPre.witness.spec
      IsaWitness.Std.Forms.SimdFpImmediate.StrPre.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdFpImmediate.Stur.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdFpImmediate.Stur.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdFpImmediate.Stur.witness.spec
      IsaWitness.Std.Forms.SimdFpImmediate.Stur.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdFpLiteral.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdFpLiteral.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdFpLiteral.witness.spec
      IsaWitness.Std.Forms.SimdFpLiteral.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdFpOrdered.Ldapur.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdFpOrdered.Ldapur.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdFpOrdered.Ldapur.witness.spec
      IsaWitness.Std.Forms.SimdFpOrdered.Ldapur.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdFpOrdered.Stlur.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdFpOrdered.Stlur.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdFpOrdered.Stlur.witness.spec
      IsaWitness.Std.Forms.SimdFpOrdered.Stlur.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdFpPair.Ldnp.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdFpPair.Ldnp.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdFpPair.Ldnp.witness.spec
      IsaWitness.Std.Forms.SimdFpPair.Ldnp.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdFpPair.LdpOffset.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdFpPair.LdpOffset.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdFpPair.LdpOffset.witness.spec
      IsaWitness.Std.Forms.SimdFpPair.LdpOffset.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdFpPair.LdpPost.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdFpPair.LdpPost.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdFpPair.LdpPost.witness.spec
      IsaWitness.Std.Forms.SimdFpPair.LdpPost.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdFpPair.LdpPre.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdFpPair.LdpPre.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdFpPair.LdpPre.witness.spec
      IsaWitness.Std.Forms.SimdFpPair.LdpPre.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdFpPair.Stnp.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdFpPair.Stnp.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdFpPair.Stnp.witness.spec
      IsaWitness.Std.Forms.SimdFpPair.Stnp.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdFpPair.StpOffset.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdFpPair.StpOffset.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdFpPair.StpOffset.witness.spec
      IsaWitness.Std.Forms.SimdFpPair.StpOffset.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdFpPair.StpPost.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdFpPair.StpPost.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdFpPair.StpPost.witness.spec
      IsaWitness.Std.Forms.SimdFpPair.StpPost.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdFpPair.StpPre.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdFpPair.StpPre.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdFpPair.StpPre.witness.spec
      IsaWitness.Std.Forms.SimdFpPair.StpPre.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdFpRegister.Ldr.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdFpRegister.Ldr.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdFpRegister.Ldr.witness.spec
      IsaWitness.Std.Forms.SimdFpRegister.Ldr.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdFpRegister.Str.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdFpRegister.Str.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdFpRegister.Str.witness.spec
      IsaWitness.Std.Forms.SimdFpRegister.Str.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdFpUnsigned.Ldr.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdFpUnsigned.Ldr.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdFpUnsigned.Ldr.witness.spec
      IsaWitness.Std.Forms.SimdFpUnsigned.Ldr.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdFpUnsigned.Str.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdFpUnsigned.Str.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdFpUnsigned.Str.witness.spec
      IsaWitness.Std.Forms.SimdFpUnsigned.Str.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.Ld1.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.Ld1.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.Ld1.witness.spec
      IsaWitness.Std.Forms.SimdStructure.Ld1.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.Ld1Lane.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.Ld1Lane.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.Ld1Lane.witness.spec
      IsaWitness.Std.Forms.SimdStructure.Ld1Lane.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.Ld1LanePost.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.Ld1LanePost.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.Ld1LanePost.witness.spec
      IsaWitness.Std.Forms.SimdStructure.Ld1LanePost.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.Ld1MultiplePost.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.Ld1MultiplePost.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.Ld1MultiplePost.witness.spec
      IsaWitness.Std.Forms.SimdStructure.Ld1MultiplePost.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.Ld1Replicate.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.Ld1Replicate.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.Ld1Replicate.witness.spec
      IsaWitness.Std.Forms.SimdStructure.Ld1Replicate.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.Ld1ReplicatePost.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.Ld1ReplicatePost.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.Ld1ReplicatePost.witness.spec
      IsaWitness.Std.Forms.SimdStructure.Ld1ReplicatePost.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.Ld2.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.Ld2.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.Ld2.witness.spec
      IsaWitness.Std.Forms.SimdStructure.Ld2.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.Ld2Lane.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.Ld2Lane.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.Ld2Lane.witness.spec
      IsaWitness.Std.Forms.SimdStructure.Ld2Lane.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.Ld2LanePost.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.Ld2LanePost.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.Ld2LanePost.witness.spec
      IsaWitness.Std.Forms.SimdStructure.Ld2LanePost.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.Ld2MultiplePost.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.Ld2MultiplePost.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.Ld2MultiplePost.witness.spec
      IsaWitness.Std.Forms.SimdStructure.Ld2MultiplePost.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.Ld2Replicate.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.Ld2Replicate.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.Ld2Replicate.witness.spec
      IsaWitness.Std.Forms.SimdStructure.Ld2Replicate.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.Ld2ReplicatePost.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.Ld2ReplicatePost.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.Ld2ReplicatePost.witness.spec
      IsaWitness.Std.Forms.SimdStructure.Ld2ReplicatePost.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.Ld3.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.Ld3.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.Ld3.witness.spec
      IsaWitness.Std.Forms.SimdStructure.Ld3.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.Ld3Lane.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.Ld3Lane.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.Ld3Lane.witness.spec
      IsaWitness.Std.Forms.SimdStructure.Ld3Lane.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.Ld3LanePost.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.Ld3LanePost.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.Ld3LanePost.witness.spec
      IsaWitness.Std.Forms.SimdStructure.Ld3LanePost.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.Ld3MultiplePost.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.Ld3MultiplePost.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.Ld3MultiplePost.witness.spec
      IsaWitness.Std.Forms.SimdStructure.Ld3MultiplePost.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.Ld3Replicate.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.Ld3Replicate.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.Ld3Replicate.witness.spec
      IsaWitness.Std.Forms.SimdStructure.Ld3Replicate.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.Ld3ReplicatePost.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.Ld3ReplicatePost.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.Ld3ReplicatePost.witness.spec
      IsaWitness.Std.Forms.SimdStructure.Ld3ReplicatePost.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.Ld4.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.Ld4.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.Ld4.witness.spec
      IsaWitness.Std.Forms.SimdStructure.Ld4.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.Ld4Lane.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.Ld4Lane.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.Ld4Lane.witness.spec
      IsaWitness.Std.Forms.SimdStructure.Ld4Lane.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.Ld4LanePost.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.Ld4LanePost.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.Ld4LanePost.witness.spec
      IsaWitness.Std.Forms.SimdStructure.Ld4LanePost.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.Ld4MultiplePost.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.Ld4MultiplePost.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.Ld4MultiplePost.witness.spec
      IsaWitness.Std.Forms.SimdStructure.Ld4MultiplePost.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.Ld4Replicate.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.Ld4Replicate.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.Ld4Replicate.witness.spec
      IsaWitness.Std.Forms.SimdStructure.Ld4Replicate.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.Ld4ReplicatePost.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.Ld4ReplicatePost.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.Ld4ReplicatePost.witness.spec
      IsaWitness.Std.Forms.SimdStructure.Ld4ReplicatePost.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.St1.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.St1.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.St1.witness.spec
      IsaWitness.Std.Forms.SimdStructure.St1.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.St1Lane.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.St1Lane.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.St1Lane.witness.spec
      IsaWitness.Std.Forms.SimdStructure.St1Lane.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.St1LanePost.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.St1LanePost.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.St1LanePost.witness.spec
      IsaWitness.Std.Forms.SimdStructure.St1LanePost.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.St1MultiplePost.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.St1MultiplePost.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.St1MultiplePost.witness.spec
      IsaWitness.Std.Forms.SimdStructure.St1MultiplePost.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.St2.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.St2.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.St2.witness.spec
      IsaWitness.Std.Forms.SimdStructure.St2.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.St2Lane.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.St2Lane.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.St2Lane.witness.spec
      IsaWitness.Std.Forms.SimdStructure.St2Lane.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.St2LanePost.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.St2LanePost.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.St2LanePost.witness.spec
      IsaWitness.Std.Forms.SimdStructure.St2LanePost.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.St2MultiplePost.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.St2MultiplePost.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.St2MultiplePost.witness.spec
      IsaWitness.Std.Forms.SimdStructure.St2MultiplePost.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.St3.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.St3.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.St3.witness.spec
      IsaWitness.Std.Forms.SimdStructure.St3.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.St3Lane.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.St3Lane.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.St3Lane.witness.spec
      IsaWitness.Std.Forms.SimdStructure.St3Lane.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.St3LanePost.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.St3LanePost.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.St3LanePost.witness.spec
      IsaWitness.Std.Forms.SimdStructure.St3LanePost.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.St3MultiplePost.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.St3MultiplePost.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.St3MultiplePost.witness.spec
      IsaWitness.Std.Forms.SimdStructure.St3MultiplePost.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.St4.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.St4.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.St4.witness.spec
      IsaWitness.Std.Forms.SimdStructure.St4.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.St4Lane.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.St4Lane.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.St4Lane.witness.spec
      IsaWitness.Std.Forms.SimdStructure.St4Lane.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.St4LanePost.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.St4LanePost.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.St4LanePost.witness.spec
      IsaWitness.Std.Forms.SimdStructure.St4LanePost.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.SimdStructure.St4MultiplePost.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.SimdStructure.St4MultiplePost.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.SimdStructure.St4MultiplePost.witness.spec
      IsaWitness.Std.Forms.SimdStructure.St4MultiplePost.witness.effects (by decide +kernel)
