/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.ExceptionPmuAgreementDefs
public import IsaWitness.ModelIface.Core.Interface.Agreement
public import IsaWitness.ModelIface.Arch.Interface.Defs.StepExports
public import IsaWitness.Cycle.Interface.S3.CensusDefs
public import IsaWitness.ModelIface.Step.Kit.ArchAliases
import IsaWitness.ModelIface.Step.Agreement.Internal.RegimeAgreement
import IsaWitness.ModelIface.Step.Agreement.Internal.ExceptionPmuAgreement
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Copy
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Shared
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ExceptionBrbeAgreement

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg IsaWitness.Std.Kit.Closure
    IsaWitness.Std.Kit.Closure.RL
open IsaWitness.Std.SimdAccess IsaWitness.Std.Regime
open IsaWitness.Std.UserView (ResRel)
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

@[expose] public section

@[expose] def enableReads : List Loc :=
  (regimeReads ++ Mem.CallFootprintCore.allPStateLocs ++
    [.bBitVec_64 .BRBFCR_EL1, .bBitVec_64 .MDCR_EL3, .bBitVec_64 .BRBCR_EL1,
     .bBitVec_64 .BRBCR_EL2, .bBitVec_64 .TCR_EL1, .bBitVec_64 .TCR_EL2, .bBitVec_64 .TCR_EL3,
     .bBitVec_64 .BRBIDR0_EL1, .bInt .NUM_BRBE_RECORDS,
     .bInt .__cycle_count,
     .bInt .__last_cycle_count,
     .bBool .__last_branch_valid,
     .field .TSTATE,
     .bVector_BitVec_64_64 .Records_SRC,
     .bVector_BitVec_64_64 .Records_TGT,
     .bVector_BitVec_64_64
         .Records_INF]) ++ IsaWitness.Std.UserView.ExceptionPmuAgreement.enableReads

def EnableAgreement {α : Type} (p : SailM α) : Prop := ActionRequires enableReads p

end
end IsaWitness.Std.UserView.ExceptionBrbeAgreement
