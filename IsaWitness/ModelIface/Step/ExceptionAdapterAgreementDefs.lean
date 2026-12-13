/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Agreement.Internal.RegimeAgreement
public import IsaWitness.ModelIface.Step.ExceptionEntryAgreementDefs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ExceptionAdapterAgreement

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
    [.bBitVec_64 .MDCR_EL3, .bBitVec_64 .MDCR_EL2, .bBitVec_64 .MDSCR_EL1, .bBitVec_64 .HFGITR_EL2,
     .bBitVec_32 .__ThisInstr, .bBitVec_32 ._HDCR, .bBitVec_32 ._HCR, .bBitVec_4 .__currentCond,
         .field .«__ThisInstrEnc», .field
             .«_PC»]) ++ IsaWitness.Std.UserView.ExceptionEntryAgreement.reads

def EnableAgreement {α : Type} (p : SailM α) : Prop := ActionRequires enableReads p

end
end IsaWitness.Std.UserView.ExceptionAdapterAgreement
