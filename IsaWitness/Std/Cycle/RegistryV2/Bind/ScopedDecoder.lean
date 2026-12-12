/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.Classified
public import IsaWitness.Std.Cycle.RegistryV2.Bind.Omission

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

open IsaWitness.Std.Cycle IsaWitness.Std.RegistryV2.Sve
namespace Bind

def scopedDecoder : Decoder Classified (Key model) Omission where
  select x := (keyedDecoder Empty pinnedGroup true).select x.query
  source x := (keyedDecoder Empty pinnedGroup true).source x.query
  approved _ k _ := k = omitted
  terminal _ := False

end Bind

end
end IsaWitness.Std.RegistryV2
