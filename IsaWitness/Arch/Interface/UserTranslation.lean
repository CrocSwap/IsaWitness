/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.UserView

@[expose] public noncomputable section
set_option autoImplicit false

namespace IsaWitness.Std.UserTranslation
open IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.Std (State)

/-- The EL0 data-read translation of `va`. -/
def readTranslation (s : State) (va : BitVec 64) : Option Result :=
  (cfgAt s va).map fun c =>
    translate c (memOf s) { fetch := false, read := true, write := false, aligned := true } va

/-- The EL0 instruction-fetch translation of `va`. -/
def fetchTranslation (s : State) (va : BitVec 64) : Option Result :=
  (cfgAt s va).map fun c =>
    translate c (memOf s) { fetch := true, read := false, write := false, aligned := true } va

/-- The physical address and attributes of the single successful result. -/
def okAttrs (r : Result) : Option (Nat × Attrs) :=
  match r.alts with
  | [{ outcome := .ok pa a _ _, update := _ }] => some (pa, a)
  | _ => none

end IsaWitness.Std.UserTranslation
end
