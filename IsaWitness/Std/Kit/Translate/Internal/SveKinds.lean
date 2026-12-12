/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Features.Defs

@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.Translate
set_option autoImplicit false

/-- (decision 274) The access types translation handles alike: GPR, IFETCH, ASIMD (d2.7) and SVE (D260). The model's
translation never branches on SVE against ASIMD (the SVE-specific arms are the MPAM streaming bit, false outside
streaming mode, and the access-kind label of the memory events). -/
def TranslateKind (t : AccessType) : Prop :=
  t = AccessType.AccessType_GPR ∨ t = AccessType.AccessType_IFETCH ∨ t = AccessType.AccessType_ASIMD ∨
    t = AccessType.AccessType_SVE

/-- (decision 274) The data access types of the memory lemmas: GPR, ASIMD (d2.7) and SVE (D260). -/
def DataKind (t : AccessType) : Prop :=
  t = AccessType.AccessType_GPR ∨ t = AccessType.AccessType_ASIMD ∨ t = AccessType.AccessType_SVE

end IsaWitness.Std.Translate
end
