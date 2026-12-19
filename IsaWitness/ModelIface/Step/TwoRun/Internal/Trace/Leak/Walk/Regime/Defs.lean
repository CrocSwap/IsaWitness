/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.Regime

@[expose] public noncomputable section
namespace IsaWitness.Std.Leak.WalkRegime
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Regime
set_option autoImplicit false

/-- `IsSecureBelowEL3`, value. -/
def secBelowR (r : Regs) : Bool :=
  if haveEL r EL3 then _get_SCRType_NS (scrGen r) == 0#1
  else if haveEL r EL2 && (!featureAt r .FEAT_SEL2 || !haveAArch64 r) then false
  else true

/-- `ELUsingAArch32 el`, value, for `el ≠ EL0`. -/
def elUsingR (el : BitVec 2) (r : Regs) : Bool :=
  let secure := secBelowR r
  if !haveAArch32EL r el then false
  else if secure && el == EL2 then false
  else if !haveAArch64 r then true
  else
    let scr3 := Register.SCR_EL3.get r
    let hcr := Register.HCR_EL2.get r
    let below : Bool :=
      if haveEL r EL3 && (!secure || !featureAt r .FEAT_SEL2 || _get_SCR_EL3_Type_EEL2 scr3 == 0#1)
      then _get_SCR_EL3_Type_RW scr3 == 0#1 else false
    let atEl1 : Bool :=
      if below then true
      else if haveEL r EL2 &&
          (!secure || (featureAt r .FEAT_SEL2 && _get_SCR_EL3_Type_EEL2 scr3 == 1#1)) &&
          !(featureAt r .FEAT_VHE && (_get_HCR_EL2_Type_E2H hcr +++ _get_HCR_EL2_Type_TGE hcr) ==
            0b11#2)
      then _get_HCR_EL2_Type_RW hcr == 0#1 else false
    (below && el != EL3) || (atEl1 && (el == EL1 || el == EL0))

/-- `EL2Enabled`, value. -/
def el2EnabledR (r : Regs) : Bool :=
  if haveEL r EL2 then
    if !haveEL r EL3 then true
    else if _get_SCRType_NS (scrGen r) == 1#1 then true
    else featureAt r .FEAT_SEL2 && !elUsingR EL3 r && _get_SCR_EL3_Type_EEL2
        (Register.SCR_EL3.get r) == 1#1
  else false

/-- `ELIsInHost EL0`, value. -/
def host0R (r : Regs) : Bool :=
  featureAt r .FEAT_VHE && !elUsingR EL2 r && el2EnabledR r &&
    ((_get_HCR_EL2_Type_E2H (Register.HCR_EL2.get r) +++ _get_HCR_EL2_Type_TGE
      (Register.HCR_EL2.get r)) == 0b11#2)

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
