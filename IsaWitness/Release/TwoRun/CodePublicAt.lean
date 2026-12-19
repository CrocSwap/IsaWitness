/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.LoadTableDefs

public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Translate
set_option autoImplicit false

/-- The physical byte an EL0 fetch of `va` reads in `s` is public memory. -/
@[expose] def CodePublicAt (pubMem : Nat → Prop) (s : State) (va : BitVec 64) : Prop :=
  ∀ c pa u, cfgAt s va = some c →
    okResult (translate c (memOf s) fetchAccess va) = some (pa, u) → pubMem pa

end IsaWitness.Release.TwoRun
