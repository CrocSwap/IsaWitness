/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public import IsaWitness.Std.Cycle.RegistryV2.Program

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

namespace Sve

/-- Eight typed payloads of this opt-in. No proofs are extracted as data. -/
structure Programs where
  cntb : Program Sve.cntb
  dup : Program Sve.dup
  ptrue : Program Sve.ptrue
  whilelo : Program Sve.whilelo
  ld1bBi : Program Sve.ld1bBi
  ld1bBr : Program Sve.ld1bBr
  st1bBi : Program Sve.st1bBi
  st1bBr : Program Sve.st1bBr

end Sve

end
end IsaWitness.Std.RegistryV2
