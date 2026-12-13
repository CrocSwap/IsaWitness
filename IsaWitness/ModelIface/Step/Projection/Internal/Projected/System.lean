/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.BtiEffects
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.BtiEffects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases.Defs
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureGate.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Branch.GcsPlan.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Branch.GcsPlan.Hcrx
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SysTable
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SysTableCore
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SysTableCore.Defs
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLength
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLength
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLengthQuery
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLengthQuery.Defs
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnable
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnable.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ScalarFP.EffectBounds
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ScalarFP.EffectBounds.Defs
public import IsaWitness.ModelIface.Step.ProjectedForm
public import IsaWitness.ModelIface.Step.Projection.Internal.SystemProjection
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! Per-form projection theorems. Generated by `scripts/gen_projections.py`. -/

open IsaWitness.Std.UserView
set_option autoImplicit false

theorem IsaWitness.Std.Forms.System.Autia.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.System.Autia.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.System.Autia.witness.spec
      IsaWitness.Std.Forms.System.Autia.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.Autib.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.System.Autib.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.System.Autib.witness.spec
      IsaWitness.Std.Forms.System.Autib.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.Brk.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.System.Brk.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.System.Brk.witness.spec
      IsaWitness.Std.Forms.System.Brk.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.Chkfeat.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.System.Chkfeat.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.System.Chkfeat.witness.spec
      IsaWitness.Std.Forms.System.Chkfeat.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.Clrbhb.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.System.Clrbhb.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.System.Clrbhb.witness.spec
      IsaWitness.Std.Forms.System.Clrbhb.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.Csdb.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.System.Csdb.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.System.Csdb.witness.spec
      IsaWitness.Std.Forms.System.Csdb.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.Dcps1.projStep : ProjectedForm systemEffectsProfile
    IsaWitness.Std.Forms.System.Dcps1.fullWitness.spec :=
  @liftable_projStep systemEffectsProfile _ IsaWitness.Std.Forms.System.Dcps1.fullWitness.spec
      IsaWitness.Std.Forms.System.Dcps1.fullWitness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.Dcps2.projStep : ProjectedForm systemEffectsProfile
    IsaWitness.Std.Forms.System.Dcps2.fullWitness.spec :=
  @liftable_projStep systemEffectsProfile _ IsaWitness.Std.Forms.System.Dcps2.fullWitness.spec
      IsaWitness.Std.Forms.System.Dcps2.fullWitness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.Dcps3.projStep : ProjectedForm systemEffectsProfile
    IsaWitness.Std.Forms.System.Dcps3.fullWitness.spec :=
  @liftable_projStep systemEffectsProfile _ IsaWitness.Std.Forms.System.Dcps3.fullWitness.spec
      IsaWitness.Std.Forms.System.Dcps3.fullWitness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.Dgh.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.System.Dgh.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.System.Dgh.witness.spec
      IsaWitness.Std.Forms.System.Dgh.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.Dmb.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.System.Dmb.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.System.Dmb.witness.spec
      IsaWitness.Std.Forms.System.Dmb.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.Dsb.projStep : ProjectedForm systemEffectsProfile
    IsaWitness.Std.Forms.System.Dsb.witness.spec :=
  @liftable_projStep systemEffectsProfile _ IsaWitness.Std.Forms.System.Dsb.witness.spec
      IsaWitness.Std.Forms.System.Dsb.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.DsbNxs.projStep : ProjectedForm systemEffectsProfile
    IsaWitness.Std.Forms.System.DsbNxs.witness.spec :=
  @liftable_projStep systemEffectsProfile _ IsaWitness.Std.Forms.System.DsbNxs.witness.spec
      IsaWitness.Std.Forms.System.DsbNxs.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.Esb.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.System.Esb.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.System.Esb.witness.spec
      IsaWitness.Std.Forms.System.Esb.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.Hint.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.System.Hint.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.System.Hint.witness.spec
      IsaWitness.Std.Forms.System.Hint.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.Hlt.projStep : ProjectedForm systemEffectsProfile
    IsaWitness.Std.Forms.System.Hlt.witness.spec :=
  @liftable_projStep systemEffectsProfile _ IsaWitness.Std.Forms.System.Hlt.witness.spec
      IsaWitness.Std.Forms.System.Hlt.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.Hvc.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.System.Hvc.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.System.Hvc.witness.spec
      IsaWitness.Std.Forms.System.Hvc.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.Isb.projStep : ProjectedForm systemEffectsProfile
    IsaWitness.Std.Forms.System.Isb.witness.spec :=
  @liftable_projStep systemEffectsProfile _ IsaWitness.Std.Forms.System.Isb.witness.spec
      IsaWitness.Std.Forms.System.Isb.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.Mrs.projStep : ProjectedForm systemProfile
    IsaWitness.Std.Forms.System.Mrs.fullWitness.spec :=
  @liftable_projStep systemProfile _ IsaWitness.Std.Forms.System.Mrs.fullWitness.spec
      IsaWitness.Std.Forms.System.Mrs.fullWitness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.Msr.projStep : ProjectedForm systemProfile
    IsaWitness.Std.Forms.System.Msr.fullWitness.spec :=
  @liftable_projStep systemProfile _ IsaWitness.Std.Forms.System.Msr.fullWitness.spec
      IsaWitness.Std.Forms.System.Msr.fullWitness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.MsrImmediate.projStep : ProjectedForm systemProfile
    IsaWitness.Std.Forms.System.MsrImmediate.fullWitness.spec :=
  @liftable_projStep systemProfile _ IsaWitness.Std.Forms.System.MsrImmediate.fullWitness.spec
      IsaWitness.Std.Forms.System.MsrImmediate.fullWitness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.Nop.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.System.Nop.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.System.Nop.witness.spec
      IsaWitness.Std.Forms.System.Nop.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.Psb.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.System.Psb.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.System.Psb.witness.spec
      IsaWitness.Std.Forms.System.Psb.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.Sb.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.System.Sb.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.System.Sb.witness.spec
      IsaWitness.Std.Forms.System.Sb.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.Sev.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.System.Sev.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.System.Sev.witness.spec
      IsaWitness.Std.Forms.System.Sev.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.Sevl.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.System.Sevl.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.System.Sevl.witness.spec
      IsaWitness.Std.Forms.System.Sevl.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.Smc.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.System.Smc.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.System.Smc.witness.spec
      IsaWitness.Std.Forms.System.Smc.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.Svc.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.System.Svc.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.System.Svc.witness.spec
      IsaWitness.Std.Forms.System.Svc.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.Sys.projStep : ProjectedForm systemProfile
    IsaWitness.Std.Forms.System.Sys.fullWitness.spec :=
  @liftable_projStep systemProfile _ IsaWitness.Std.Forms.System.Sys.fullWitness.spec
      IsaWitness.Std.Forms.System.Sys.fullWitness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.Sysl.projStep : ProjectedForm systemProfile
    IsaWitness.Std.Forms.System.Sysl.fullWitness.spec :=
  @liftable_projStep systemProfile _ IsaWitness.Std.Forms.System.Sysl.fullWitness.spec
      IsaWitness.Std.Forms.System.Sysl.fullWitness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.Sysp.projStep : ProjectedForm systemEffectsProfile
    IsaWitness.Std.Forms.System.Sysp.fullWitness.spec :=
  @liftable_projStep systemEffectsProfile _ IsaWitness.Std.Forms.System.Sysp.fullWitness.spec
      IsaWitness.Std.Forms.System.Sysp.fullWitness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.Tsb.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.System.Tsb.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.System.Tsb.witness.spec
      IsaWitness.Std.Forms.System.Tsb.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.Udf.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.System.Udf.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.System.Udf.witness.spec
      IsaWitness.Std.Forms.System.Udf.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.Wfe.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.System.Wfe.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.System.Wfe.witness.spec
      IsaWitness.Std.Forms.System.Wfe.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.Wfet.projStep : ProjectedForm systemEffectsProfile
    IsaWitness.Std.Forms.System.Wfet.fullWitness.spec :=
  @liftable_projStep systemEffectsProfile _ IsaWitness.Std.Forms.System.Wfet.fullWitness.spec
      IsaWitness.Std.Forms.System.Wfet.fullWitness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.Wfi.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.System.Wfi.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.System.Wfi.witness.spec
      IsaWitness.Std.Forms.System.Wfi.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.Wfit.projStep : ProjectedForm systemEffectsProfile
    IsaWitness.Std.Forms.System.Wfit.fullWitness.spec :=
  @liftable_projStep systemEffectsProfile _ IsaWitness.Std.Forms.System.Wfit.fullWitness.spec
      IsaWitness.Std.Forms.System.Wfit.fullWitness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.Yield.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.System.Yield.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.System.Yield.witness.spec
      IsaWitness.Std.Forms.System.Yield.witness.effects (by decide +kernel)
