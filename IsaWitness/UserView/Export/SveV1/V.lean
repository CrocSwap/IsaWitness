/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.UserView.Interface.SveV1.V

namespace IsaWitness.Std.UserView
set_option autoImplicit false

/-- The low slice is the legacy SIMD register. Recombination recovers the entire
architectural register, including bits above the active vector length. -/
public theorem sveViewFacts : SveViewFacts where
  legacy _ := rfl
  vector s i := BitVec.extractLsb'_append_extractLsb' (w := 1920) (len := 128)
    (x := s.regs._Z[i])
  pred _ _ := rfl
  firstFault _ := rfl

end IsaWitness.Std.UserView
