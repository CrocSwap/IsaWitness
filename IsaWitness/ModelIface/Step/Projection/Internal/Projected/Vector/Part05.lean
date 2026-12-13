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
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureGate.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.GprResult
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.GprResult
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.GprResult.Defs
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
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnable
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnable.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnableModel
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnableModel.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorHalves.Defs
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases.Defs
public import IsaWitness.ModelIface.Step.ProjectedForm
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! Per-form projection theorems. Generated by `scripts/gen_projections.py`. -/

open IsaWitness.Std.UserView
set_option autoImplicit false

theorem IsaWitness.Std.Forms.VectorArithmetic.NegVector.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.VectorArithmetic.NegVector.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.VectorArithmetic.NegVector.witness.spec
      IsaWitness.Std.Forms.VectorArithmetic.NegVector.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.VectorArithmetic.PmulVector.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.VectorArithmetic.PmulVector.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.VectorArithmetic.PmulVector.witness.spec
      IsaWitness.Std.Forms.VectorArithmetic.PmulVector.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.VectorArithmetic.Raddhn.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.VectorArithmetic.Raddhn.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.VectorArithmetic.Raddhn.witness.spec
      IsaWitness.Std.Forms.VectorArithmetic.Raddhn.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.VectorArithmetic.Rbit.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.VectorArithmetic.Rbit.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.VectorArithmetic.Rbit.witness.spec
      IsaWitness.Std.Forms.VectorArithmetic.Rbit.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.VectorArithmetic.Rev16.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.VectorArithmetic.Rev16.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.VectorArithmetic.Rev16.witness.spec
      IsaWitness.Std.Forms.VectorArithmetic.Rev16.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.VectorArithmetic.Rev32.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.VectorArithmetic.Rev32.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.VectorArithmetic.Rev32.witness.spec
      IsaWitness.Std.Forms.VectorArithmetic.Rev32.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.VectorArithmetic.Rev64.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.VectorArithmetic.Rev64.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.VectorArithmetic.Rev64.witness.spec
      IsaWitness.Std.Forms.VectorArithmetic.Rev64.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.VectorArithmetic.Rshrn.projStep : ProjectedForm v1Profile
    IsaWitness.Std.Forms.VectorArithmetic.Rshrn.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.VectorArithmetic.Rshrn.witness.spec
      IsaWitness.Std.Forms.VectorArithmetic.Rshrn.witness.effects (by decide +kernel)
