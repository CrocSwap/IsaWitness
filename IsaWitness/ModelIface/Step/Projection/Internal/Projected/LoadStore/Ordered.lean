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
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Ordered
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Ordered.Defs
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

theorem IsaWitness.Std.Forms.LoadStore.Ordered.LDAPR.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Ordered.LDAPR.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Ordered.LDAPR.witness.spec
      IsaWitness.Std.Forms.LoadStore.Ordered.LDAPR.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Ordered.LDAPRB.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Ordered.LDAPRB.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Ordered.LDAPRB.witness.spec
      IsaWitness.Std.Forms.LoadStore.Ordered.LDAPRB.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Ordered.LDAPRH.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Ordered.LDAPRH.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Ordered.LDAPRH.witness.spec
      IsaWitness.Std.Forms.LoadStore.Ordered.LDAPRH.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Ordered.LDAPR_WB.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Ordered.LDAPR_WB.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Ordered.LDAPR_WB.witness.spec
      IsaWitness.Std.Forms.LoadStore.Ordered.LDAPR_WB.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Ordered.LDAPUR.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Ordered.LDAPUR.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Ordered.LDAPUR.witness.spec
      IsaWitness.Std.Forms.LoadStore.Ordered.LDAPUR.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURB.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURB.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURB.witness.spec
      IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURB.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURH.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURH.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURH.witness.spec
      IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURH.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURSB.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURSB.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURSB.witness.spec
      IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURSB.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURSH.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURSH.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURSH.witness.spec
      IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURSH.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURSW.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURSW.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURSW.witness.spec
      IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURSW.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Ordered.LDAR.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Ordered.LDAR.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Ordered.LDAR.witness.spec
      IsaWitness.Std.Forms.LoadStore.Ordered.LDAR.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Ordered.LDARB.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Ordered.LDARB.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Ordered.LDARB.witness.spec
      IsaWitness.Std.Forms.LoadStore.Ordered.LDARB.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Ordered.LDARH.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Ordered.LDARH.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Ordered.LDARH.witness.spec
      IsaWitness.Std.Forms.LoadStore.Ordered.LDARH.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Ordered.LDLAR.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Ordered.LDLAR.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Ordered.LDLAR.witness.spec
      IsaWitness.Std.Forms.LoadStore.Ordered.LDLAR.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Ordered.LDLARB.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Ordered.LDLARB.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Ordered.LDLARB.witness.spec
      IsaWitness.Std.Forms.LoadStore.Ordered.LDLARB.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Ordered.LDLARH.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Ordered.LDLARH.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Ordered.LDLARH.witness.spec
      IsaWitness.Std.Forms.LoadStore.Ordered.LDLARH.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Ordered.STLLR.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Ordered.STLLR.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Ordered.STLLR.witness.spec
      IsaWitness.Std.Forms.LoadStore.Ordered.STLLR.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Ordered.STLLRB.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Ordered.STLLRB.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Ordered.STLLRB.witness.spec
      IsaWitness.Std.Forms.LoadStore.Ordered.STLLRB.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Ordered.STLLRH.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Ordered.STLLRH.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Ordered.STLLRH.witness.spec
      IsaWitness.Std.Forms.LoadStore.Ordered.STLLRH.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Ordered.STLR.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Ordered.STLR.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Ordered.STLR.witness.spec
      IsaWitness.Std.Forms.LoadStore.Ordered.STLR.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Ordered.STLRB.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Ordered.STLRB.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Ordered.STLRB.witness.spec
      IsaWitness.Std.Forms.LoadStore.Ordered.STLRB.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Ordered.STLRH.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Ordered.STLRH.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Ordered.STLRH.witness.spec
      IsaWitness.Std.Forms.LoadStore.Ordered.STLRH.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Ordered.STLR_WB.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Ordered.STLR_WB.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Ordered.STLR_WB.witness.spec
      IsaWitness.Std.Forms.LoadStore.Ordered.STLR_WB.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Ordered.STLUR.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Ordered.STLUR.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Ordered.STLUR.witness.spec
      IsaWitness.Std.Forms.LoadStore.Ordered.STLUR.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Ordered.STLURB.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Ordered.STLURB.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Ordered.STLURB.witness.spec
      IsaWitness.Std.Forms.LoadStore.Ordered.STLURB.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.LoadStore.Ordered.STLURH.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.LoadStore.Ordered.STLURH.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.LoadStore.Ordered.STLURH.witness.spec
      IsaWitness.Std.Forms.LoadStore.Ordered.STLURH.witness.effects (by decide +kernel)
