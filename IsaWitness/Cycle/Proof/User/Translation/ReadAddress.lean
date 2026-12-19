/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.StateFacts

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Release
namespace IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false

/-- Physical address an aligned EL0 data read of `va` reaches. -/
def el0ReadPA? (s : State) (va : BitVec 64) : Option Nat :=
  (cfgAt s va).bind fun c =>
    (okResult (translate c (memOf s) readAccess va)).map Prod.fst

end IsaWitness.Cycle.Proof.User.Translation
