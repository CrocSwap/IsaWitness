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
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Branch.GcsPlan.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Branch.GcsPlan.Hcrx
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
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.GcsPush
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.GcsPush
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

theorem IsaWitness.Std.Forms.Branch.B.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.Branch.B.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.Branch.B.witness.spec
      IsaWitness.Std.Forms.Branch.B.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.Branch.BCCond.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.Branch.BCCond.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.Branch.BCCond.witness.spec
      IsaWitness.Std.Forms.Branch.BCCond.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.Branch.BCond.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.Branch.BCond.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.Branch.BCond.witness.spec
      IsaWitness.Std.Forms.Branch.BCond.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.Branch.BL.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.Branch.BL.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.Branch.BL.witness.spec
      IsaWitness.Std.Forms.Branch.BL.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.Branch.BLR.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.Branch.BLR.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.Branch.BLR.witness.spec
      IsaWitness.Std.Forms.Branch.BLR.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.Branch.BLRA.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.Branch.BLRA.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.Branch.BLRA.witness.spec
      IsaWitness.Std.Forms.Branch.BLRA.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.Branch.BR.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.Branch.BR.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.Branch.BR.witness.spec
      IsaWitness.Std.Forms.Branch.BR.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.Branch.BRA.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.Branch.BRA.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.Branch.BRA.witness.spec
      IsaWitness.Std.Forms.Branch.BRA.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.Branch.BTI.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.Branch.BTI.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.Branch.BTI.witness.spec
      IsaWitness.Std.Forms.Branch.BTI.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.Branch.CBNZ.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.Branch.CBNZ.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.Branch.CBNZ.witness.spec
      IsaWitness.Std.Forms.Branch.CBNZ.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.Branch.CBZ.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.Branch.CBZ.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.Branch.CBZ.witness.spec
      IsaWitness.Std.Forms.Branch.CBZ.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.Branch.DRPS.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.Branch.DRPS.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.Branch.DRPS.witness.spec
      IsaWitness.Std.Forms.Branch.DRPS.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.Branch.ERET.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.Branch.ERET.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.Branch.ERET.witness.spec
      IsaWitness.Std.Forms.Branch.ERET.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.Branch.ERETA.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.Branch.ERETA.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.Branch.ERETA.witness.spec
      IsaWitness.Std.Forms.Branch.ERETA.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.Branch.GCSB.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.Branch.GCSB.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.Branch.GCSB.witness.spec
      IsaWitness.Std.Forms.Branch.GCSB.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.Branch.RET.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.Branch.RET.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.Branch.RET.witness.spec
      IsaWitness.Std.Forms.Branch.RET.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.Branch.RETA.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.Branch.RETA.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.Branch.RETA.witness.spec
      IsaWitness.Std.Forms.Branch.RETA.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.Branch.TBNZ.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.Branch.TBNZ.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.Branch.TBNZ.witness.spec
      IsaWitness.Std.Forms.Branch.TBNZ.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.Branch.TBZ.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.Branch.TBZ.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.Branch.TBZ.witness.spec
      IsaWitness.Std.Forms.Branch.TBZ.witness.effects (by decide +kernel)
