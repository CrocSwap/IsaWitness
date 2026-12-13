/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.P.Model.SimdAccess

@[expose] public section

-- CORE: total transcription of the model's security-state query at EL0, the base of every access
-- descriptor.
/-!
# The security state of an EL0 access

`SecurityStateAtEL EL0` as a function of the registers. Its one draw (site 503) is unused. Under
FEAT_RME the model
reaches `Unreachable` for two `SCR_EL3.{NSE, NS}` encodings: `10`, and `00` without FEAT_SEL2. The
schema's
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




end

end IsaWitness.Std.Mem
