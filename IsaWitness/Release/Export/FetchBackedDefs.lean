/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22

@[expose] public section
namespace IsaWitness.Release.Export.CodeFetchView
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Translate
set_option autoImplicit false

/-- The EL0 fetch walk of `x` reads only backed, non-device descriptor bytes. -/
def FetchBacked (u : State) (x : BitVec 64) : Prop :=
  ∀ c, cfgAt u x = some c → ∀ a ∈ (translate c
      (memOf u) IsaWitness.Std.UserView.fetchAccess x).reads, ∀ i < 8,
    (u.mem.get? (a + i)).isSome ∧ isMMIO (a + i) = false

end IsaWitness.Release.Export.CodeFetchView
