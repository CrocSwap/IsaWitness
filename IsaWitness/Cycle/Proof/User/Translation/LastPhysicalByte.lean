/- SPDX-License-Identifier: Apache-2.0 -/
module

@[expose] public noncomputable section
namespace IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false

/-- Last physical byte written, even when the list repeats an address. -/
def lastPhysical (ws : List (Nat × BitVec 8)) (p : Nat) : Option (BitVec 8) :=
  (ws.reverse.find? fun w => w.1 == p).map Prod.snd

end IsaWitness.Cycle.Proof.User.Translation
