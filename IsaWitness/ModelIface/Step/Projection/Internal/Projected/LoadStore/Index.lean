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

theorem IsaWitness.Std.Forms.LoadStore.LdrImmPost.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.LdrImmPost.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.LdrImmPost.witness.spec
      IsaWitness.Std.Forms.LoadStore.LdrImmPost.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.LdrImmPre.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.LdrImmPre.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.LdrImmPre.witness.spec
      IsaWitness.Std.Forms.LoadStore.LdrImmPre.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.LdrbImmPost.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.LdrbImmPost.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.LdrbImmPost.witness.spec
      IsaWitness.Std.Forms.LoadStore.LdrbImmPost.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.LdrbImmPre.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.LdrbImmPre.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.LdrbImmPre.witness.spec
      IsaWitness.Std.Forms.LoadStore.LdrbImmPre.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.LdrhImmPost.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.LdrhImmPost.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.LdrhImmPost.witness.spec
      IsaWitness.Std.Forms.LoadStore.LdrhImmPost.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.LdrhImmPre.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.LdrhImmPre.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.LdrhImmPre.witness.spec
      IsaWitness.Std.Forms.LoadStore.LdrhImmPre.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.LdrsbImmPost.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.LdrsbImmPost.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.LdrsbImmPost.witness.spec
      IsaWitness.Std.Forms.LoadStore.LdrsbImmPost.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.LdrsbImmPre.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.LdrsbImmPre.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.LdrsbImmPre.witness.spec
      IsaWitness.Std.Forms.LoadStore.LdrsbImmPre.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.LdrshImmPost.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.LdrshImmPost.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.LdrshImmPost.witness.spec
      IsaWitness.Std.Forms.LoadStore.LdrshImmPost.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.LdrshImmPre.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.LdrshImmPre.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.LdrshImmPre.witness.spec
      IsaWitness.Std.Forms.LoadStore.LdrshImmPre.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.LdrswImmPost.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.LdrswImmPost.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.LdrswImmPost.witness.spec
      IsaWitness.Std.Forms.LoadStore.LdrswImmPost.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.LdrswImmPre.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.LdrswImmPre.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.LdrswImmPre.witness.spec
      IsaWitness.Std.Forms.LoadStore.LdrswImmPre.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.StrImmPost.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.StrImmPost.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.StrImmPost.witness.spec
      IsaWitness.Std.Forms.LoadStore.StrImmPost.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.StrImmPre.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.StrImmPre.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.StrImmPre.witness.spec
      IsaWitness.Std.Forms.LoadStore.StrImmPre.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.StrbImmPost.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.StrbImmPost.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.StrbImmPost.witness.spec
      IsaWitness.Std.Forms.LoadStore.StrbImmPost.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.StrbImmPre.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.StrbImmPre.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.StrbImmPre.witness.spec
      IsaWitness.Std.Forms.LoadStore.StrbImmPre.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.StrhImmPost.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.StrhImmPost.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.StrhImmPost.witness.spec
      IsaWitness.Std.Forms.LoadStore.StrhImmPost.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.StrhImmPre.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.StrhImmPre.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.StrhImmPre.witness.spec
      IsaWitness.Std.Forms.LoadStore.StrhImmPre.witness.effects (by decide +kernel)
