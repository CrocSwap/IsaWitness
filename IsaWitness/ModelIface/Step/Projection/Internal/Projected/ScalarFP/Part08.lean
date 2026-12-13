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
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureGate.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram.Defs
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
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnable
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnable.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnableModel
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnableModel.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorLanes.Defs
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.GprResult
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.GprResult
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.GprResult.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorHalves.Defs
public import IsaWitness.ModelIface.Step.ProjectedForm
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! Per-form projection theorems. Generated by `scripts/gen_projections.py`. -/

open IsaWitness.Std.UserView
set_option autoImplicit false

theorem IsaWitness.Std.Forms.ScalarFP.Fmadd.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.ScalarFP.Fmadd.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.ScalarFP.Fmadd.witness.spec
      IsaWitness.Std.Forms.ScalarFP.Fmadd.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.ScalarFP.Fmov.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.ScalarFP.Fmov.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.ScalarFP.Fmov.witness.spec
      IsaWitness.Std.Forms.ScalarFP.Fmov.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.ScalarFP.FmovGen.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.ScalarFP.FmovGen.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.ScalarFP.FmovGen.witness.spec
      IsaWitness.Std.Forms.ScalarFP.FmovGen.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.ScalarFP.FmovImm.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.ScalarFP.FmovImm.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.ScalarFP.FmovImm.witness.spec
      IsaWitness.Std.Forms.ScalarFP.FmovImm.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.ScalarFP.Fmul.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.ScalarFP.Fmul.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.ScalarFP.Fmul.witness.spec
      IsaWitness.Std.Forms.ScalarFP.Fmul.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.ScalarFP.Fneg.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.ScalarFP.Fneg.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.ScalarFP.Fneg.witness.spec
      IsaWitness.Std.Forms.ScalarFP.Fneg.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.ScalarFP.FromIntScaled.Scvtf.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.ScalarFP.FromIntScaled.Scvtf.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.ScalarFP.FromIntScaled.Scvtf.witness.spec
      IsaWitness.Std.Forms.ScalarFP.FromIntScaled.Scvtf.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.ScalarFP.FromIntScaled.Ucvtf.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.ScalarFP.FromIntScaled.Ucvtf.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.ScalarFP.FromIntScaled.Ucvtf.witness.spec
      IsaWitness.Std.Forms.ScalarFP.FromIntScaled.Ucvtf.witness.effects (by decide +kernel)
