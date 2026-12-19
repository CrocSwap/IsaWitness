/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.SveV1.R

@[expose] public noncomputable section
namespace IsaWitness.Std.SveV1.Libc
set_option autoImplicit false

/-- Selection and the immediate byte-transfer key restriction.
    Neither a fetched word nor membership in a particular executable is assumed. -/
def Site (w : BitVec 32) (k : DeltaKey) : Prop :=
  select w (some (-1)) = some (.extra k) ∧
    (k = .cntb ∨ k = .whilelo ∨ k = .ld1bBi ∨ k = .st1bBi)

end IsaWitness.Std.SveV1.Libc
