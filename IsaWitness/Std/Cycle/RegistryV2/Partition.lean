/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Decoder

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

/-- Both directions matter. A selector cannot silently skip a possible source path. -/
structure DecoderPartitionSound {X K R : Type} (d : Decoder X K R) : Prop where
  exactPath : ∀ x out, d.source x out ↔ d.select x = out
  endPath : ∀ x, d.source x none → d.terminal x

end
end IsaWitness.Std.RegistryV2
