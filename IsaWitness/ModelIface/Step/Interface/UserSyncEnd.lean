/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs

@[expose] public noncomputable section

/-! # User Lane L1 Step Interface: `projRegs_of_syncEnd` (v10 `EntrySyncProjection`) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Regime
open IsaWitness.Std.SimdAccess

namespace IsaWitness.ModelIface.Step.UserSyncEnd
set_option autoImplicit false

class Facts : Prop where
  projRegs_of_syncEnd : ∀ {s t : State},
    SyncEnd s t →
    Register.SPESampleInFlight.get s.regs = false →
    (Register.ShouldAdvanceSS.get s.regs = true →
      featureAt s.regs .FEAT_RME = false ∧
      haveEL s.regs EL3 = true ∧
      _get_SCR_EL3_Type_NS (Register.SCR_EL3.get s.regs) = 1#1 ∧
      noAArch32Above s.regs ∧
      featureAt s.regs .FEAT_AA64EL0 = true ∧
      (s.regs.PSTATE.EL = EL2 → el2At s.regs = true) ∧
      _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1) →
    s.regs.PSTATE.EL ≠ 0#2 →
    projRegs t = projRegs s ∧ t.regs.bank_BitVec_64 = s.regs.bank_BitVec_64

end IsaWitness.ModelIface.Step.UserSyncEnd
