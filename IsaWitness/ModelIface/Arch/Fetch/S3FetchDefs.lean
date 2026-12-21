/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Run
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Std.Translate IsaWitness.Std.SimdAccess
namespace IsaWitness.ModelIface.Arch.S3Fetch
set_option autoImplicit false

/-- Epilogue-readiness postcondition matching `Step.S3SyncEnd.Facts.syncEnd_of_epilogueReady`. -/
def FetchEntryPost (s tE : State) : Prop :=
  Register.SPESampleInFlight.get tE.regs = false ∧
  (Register.ShouldAdvanceSS.get tE.regs = true →
    featureAt tE.regs .FEAT_RME = false ∧
    haveEL tE.regs EL3 = true ∧
    _get_SCR_EL3_Type_NS (Register.SCR_EL3.get tE.regs) = 1#1 ∧
    noAArch32Above tE.regs ∧
    featureAt tE.regs .FEAT_AA64EL0 = true ∧
    (tE.regs.PSTATE.EL = EL2 → el2At tE.regs = true) ∧
    _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get tE.regs) = 0#1) ∧
  Register.ShouldAdvanceIT.get tE.regs = false ∧
  Register.__BranchTaken.get tE.regs = true ∧
  Register._EDSCR.get tE.regs = Register._EDSCR.get s.regs


end IsaWitness.ModelIface.Arch.S3Fetch
