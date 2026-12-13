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
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureGate.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.BigEndian
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.BigEndian.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Ordered
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Ordered.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Atomic
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AtomicReads
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Exclusive
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.GcsPush
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Atomic
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Exclusive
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
public import IsaWitness.Arch.Interface.UserView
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

theorem IsaWitness.Std.Forms.LoadStore.Exclusive.LDAXR.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Exclusive.LDAXR.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Exclusive.LDAXR.witness.spec
      IsaWitness.Std.Forms.LoadStore.Exclusive.LDAXR.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Exclusive.LDAXRB.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Exclusive.LDAXRB.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Exclusive.LDAXRB.witness.spec
      IsaWitness.Std.Forms.LoadStore.Exclusive.LDAXRB.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Exclusive.LDAXRH.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Exclusive.LDAXRH.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Exclusive.LDAXRH.witness.spec
      IsaWitness.Std.Forms.LoadStore.Exclusive.LDAXRH.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Exclusive.LDXR.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Exclusive.LDXR.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Exclusive.LDXR.witness.spec
      IsaWitness.Std.Forms.LoadStore.Exclusive.LDXR.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Exclusive.LDXRB.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Exclusive.LDXRB.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Exclusive.LDXRB.witness.spec
      IsaWitness.Std.Forms.LoadStore.Exclusive.LDXRB.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Exclusive.LDXRH.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Exclusive.LDXRH.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Exclusive.LDXRH.witness.spec
      IsaWitness.Std.Forms.LoadStore.Exclusive.LDXRH.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Exclusive.STLXP.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Exclusive.STLXP.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Exclusive.STLXP.witness.spec
      IsaWitness.Std.Forms.LoadStore.Exclusive.STLXP.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Exclusive.STLXR.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Exclusive.STLXR.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Exclusive.STLXR.witness.spec
      IsaWitness.Std.Forms.LoadStore.Exclusive.STLXR.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Exclusive.STLXRB.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Exclusive.STLXRB.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Exclusive.STLXRB.witness.spec
      IsaWitness.Std.Forms.LoadStore.Exclusive.STLXRB.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Exclusive.STLXRH.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Exclusive.STLXRH.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Exclusive.STLXRH.witness.spec
      IsaWitness.Std.Forms.LoadStore.Exclusive.STLXRH.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Exclusive.STXP.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Exclusive.STXP.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Exclusive.STXP.witness.spec
      IsaWitness.Std.Forms.LoadStore.Exclusive.STXP.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Exclusive.STXR.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Exclusive.STXR.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Exclusive.STXR.witness.spec
      IsaWitness.Std.Forms.LoadStore.Exclusive.STXR.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Exclusive.STXRB.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Exclusive.STXRB.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Exclusive.STXRB.witness.spec
      IsaWitness.Std.Forms.LoadStore.Exclusive.STXRB.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Exclusive.STXRH.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Exclusive.STXRH.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Exclusive.STXRH.witness.spec
      IsaWitness.Std.Forms.LoadStore.Exclusive.STXRH.witness.effects (by decide +kernel)
