/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Feat
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.LoadStore.Pair
public import IsaWitness.ModelIface.Arch.Interface.Defs.LoadStore.Pair.Defs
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Effects
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Effects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.PairFrames
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Reads
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Reads.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.WbDecode
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.WbDecode.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Writeback
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Writeback.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.GcsPush
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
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
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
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
public import IsaWitness.ModelIface.Step.ProjectedForm
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! Per-form projection theorems. Generated by `scripts/gen_projections.py`. -/

open IsaWitness.Std.UserView
set_option autoImplicit false

theorem IsaWitness.Std.Forms.LoadStore.Ldnp.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Ldnp.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Ldnp.witness.spec
      IsaWitness.Std.Forms.LoadStore.Ldnp.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.LdpOffset.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.LdpOffset.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.LdpOffset.witness.spec
      IsaWitness.Std.Forms.LoadStore.LdpOffset.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.LdpPost.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.LdpPost.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.LdpPost.witness.spec
      IsaWitness.Std.Forms.LoadStore.LdpPost.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.LdpPre.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.LdpPre.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.LdpPre.witness.spec
      IsaWitness.Std.Forms.LoadStore.LdpPre.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.LdpswOffset.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.LdpswOffset.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.LdpswOffset.witness.spec
      IsaWitness.Std.Forms.LoadStore.LdpswOffset.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.LdpswPost.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.LdpswPost.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.LdpswPost.witness.spec
      IsaWitness.Std.Forms.LoadStore.LdpswPost.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.LdpswPre.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.LdpswPre.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.LdpswPre.witness.spec
      IsaWitness.Std.Forms.LoadStore.LdpswPre.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Stnp.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Stnp.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Stnp.witness.spec
      IsaWitness.Std.Forms.LoadStore.Stnp.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.StpOffset.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.StpOffset.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.StpOffset.witness.spec
      IsaWitness.Std.Forms.LoadStore.StpOffset.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.StpPost.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.StpPost.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.StpPost.witness.spec
      IsaWitness.Std.Forms.LoadStore.StpPost.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.StpPre.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.StpPre.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.StpPre.witness.spec
      IsaWitness.Std.Forms.LoadStore.StpPre.witness.effects (by decide +kernel)
