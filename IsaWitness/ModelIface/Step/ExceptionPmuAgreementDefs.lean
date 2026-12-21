/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Kit.ArchAliases
public import IsaWitness.ModelIface.Step.ExceptionSErrorAgreementDefs

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Regime
namespace IsaWitness.Std.UserView.ExceptionPmuAgreement
set_option autoImplicit false

def enableReads : List Loc :=
  regimeReads ++ Mem.CallFootprintCore.allPStateLocs ++
    [.bBool .SPESampleInFlight,
     .bBitVec_64 .SPESampleEvents,
     .bBitVec_64 .MDCR_EL2,
     .bBitVec_64 .PMCR_EL0,
     .bInt .NUM_PMU_COUNTERS,
     .field .PMUEventAccumulator,
     .bVector_BitVec_64_32 .PMEVTYPER_EL0,
     .bVector_BitVec_32_31 ._PMEVTYPER]

def EnableAgreement {α : Type} (p : SailM α) : Prop := ActionRequires enableReads p

end IsaWitness.Std.UserView.ExceptionPmuAgreement
