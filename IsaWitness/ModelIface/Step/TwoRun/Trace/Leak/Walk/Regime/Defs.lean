/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.Regime

@[expose] public noncomputable section
namespace IsaWitness.Std.Leak.WalkRegime
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Regime
set_option autoImplicit false

/-- `SecurityStateAtEL el` with FEAT_RME off: `none` is the failed `EL2Enabled` assertion. -/
def secV (el : BitVec 2) (r : Regs) : Option SecurityState :=
  if !haveEL r EL3 then some .SS_Secure
  else if el == EL3 then some .SS_Secure
  else if el == EL2 && !el2EnabledR r then none
  else some (if elUsingR EL3 r then
      (if _get_SCR_Type_NS (Register.SCR.get r) == 1#1 then .SS_NonSecure else .SS_Secure)
    else (if _get_SCR_EL3_Type_NS (Register.SCR_EL3.get r) == 1#1 then .SS_NonSecure else
          .SS_Secure))

/-- `TranslationRegime EL0` with FEAT_RME off, as a register function. -/
def regimeV (r : Regs) : Option Regime :=
  (secV r.PSTATE.EL r).map fun sec =>
    if sec == .SS_Secure && elUsingR EL3 r then .Regime_EL30 else if host0R r then .Regime_EL20 else
        .Regime_EL10

end IsaWitness.Std.Leak.WalkRegime
