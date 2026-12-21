/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.ArchAliases
public import IsaWitness.ModelIface.Core.Interface.Agreement
public import IsaWitness.ModelIface.Arch.Interface.Defs.StepExports
public import IsaWitness.Cycle.Interface.S3.CensusDefs
public import IsaWitness.ModelIface.Step.ExceptionReadSets
import IsaWitness.ModelIface.Step.Agreement.Internal.RegimeAgreement
import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemAccessAgreement
import IsaWitness.ModelIface.Step.Agreement.Internal.ExceptionVectorAgreement
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Copy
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Shared
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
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
namespace IsaWitness.Std.UserView.ExceptionDebugAgreement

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
  ((regimeReads ++ Mem.CallFootprintCore.allPStateLocs ++
    [.bBitVec_64 .MDCR_EL3, .bBitVec_64 .TCR_EL1, .bBitVec_64 .TCR_EL2, .bBitVec_64 .TCR_EL3,
     .bBitVec_64 .VBAR_EL1, .bBitVec_64 .VBAR_EL2, .bBitVec_64 .VBAR_EL3, .bBitVec_64 .SPSR_EL1,
         .bBitVec_64 .SPSR_EL2, .bBitVec_64 .SPSR_EL3, .bBitVec_64 .HPFAR_EL2, .field
             .«__ThisInstrEnc», .field .«_PC», .field .TSTATE, .bBitVec_32 .EDESR,
     .bBitVec_64 .MDCCSR_EL0,
     .bBitVec_64 .DBGPRCR_EL1,
     .bBitVec_64 .OSDLR_EL1,
     .bBitVec_64 .OSECCR_EL1,
     .bBitVec_64 .DLR_EL0,
     .bBitVec_64 .DSPSR_EL0,
     .bBitVec_64 .SCTLR_EL1,
     .bBitVec_64 .SCTLR_EL2,
     .bBitVec_64 .SCTLR_EL3,
     .bBitVec_64 .GCSCR_EL1,
     .bBitVec_64 .GCSCR_EL2,
     .bBitVec_64 .GCSCR_EL3,
     .bBitVec_32 ._EDSCR,
     .bBitVec_32 ._DBGPRCR,
     .bBitVec_32 ._DBGOSDLR,
     .bBitVec_32 ._EDECCR,
     .bSignal .DBGEN,
     .bSignal .SPIDEN,
     .bSignal .RTPIDEN,
     .bSignal .RLPIDEN]) ++ IsaWitness.Std.UserView.failTransactionReads) ++
     IsaWitness.Std.UserView.ExceptionVectorAgreement.vectorReads

def EnableAgreement {α : Type} (p : SailM α) : Prop := ActionRequires enableReads p

end
end IsaWitness.Std.UserView.ExceptionDebugAgreement
