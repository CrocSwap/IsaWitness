/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Vocab
public import IsaWitness.Base.Interface.Classify

open IsaWitness.Std IsaWitness.Std.Cycle
namespace IsaWitness.Std.RegistryV2.Bind
set_option autoImplicit false
@[expose] public section

/-- A first decode and a re-entry at a SEE floor are different queries on the same word. -/
inductive RetryQuery where
  | initial (w : BitVec 32)
  | above (w : BitVec 32) (floor : Int)

end
end IsaWitness.Std.RegistryV2.Bind
