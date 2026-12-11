/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Model.SimdAccess

@[expose] public section

-- CORE: total transcription of the model's security-state query at EL0, the base of every access descriptor.
/-!
# The security state of an EL0 access

`SecurityStateAtEL EL0` as a function of the registers. Its one draw (site 503) is unused. Under FEAT_RME the model
reaches `Unreachable` for two `SCR_EL3.{NSE, NS}` encodings: `10`, and `00` without FEAT_SEL2. The schema's
`SecurityEncodingValid` (`UserReady.securityEncoding`, v2.3.1) excludes exactly those.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Mem

noncomputable section

/-- `HaveSecureState`. -/
def haveSecureState (r : Regs) : Bool :=
  if !haveEL r EL3 then true else !(featureAt r .FEAT_RME && !featureAt r .FEAT_SEL2)

/-- The `SCR_EL3.{NSE, NS}` pair the model decodes under FEAT_RME. -/
def nseNS (r : Regs) : BitVec 2 := _get_SCR_EL3_Type_NSE (Register.SCR_EL3.get r) +++ effectiveSCR_EL3_NS r

/-- `SecurityStateAtEL EL0`. -/
def security0 (r : Regs) : SecurityState :=
  if featureAt r .FEAT_RME then
    (if nseNS r = 0b00#2 then .SS_Secure else if nseNS r = 0b01#2 then .SS_NonSecure else .SS_Realm)
  else if !haveEL r EL3 then .SS_Secure
  else if _get_SCR_EL3_Type_NS (Register.SCR_EL3.get r) == 1#1 then .SS_NonSecure else .SS_Secure

/-- The state after `SecurityStateAtEL EL0`. -/
def security0State (s : State) : State :=
  let s1 := bumpState 503 s
  if featureAt s.regs .FEAT_RME then s1 else if !haveEL s.regs EL3 then s1 else (elUsing EL3 s1).2

end

end IsaWitness.Std.Mem
