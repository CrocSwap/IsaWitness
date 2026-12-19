/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.Transfers
public import IsaWitness.Release.Export.SveV1.Libc
public import IsaWitness.Release.Export.SveV1.B
public import IsaWitness.ModelIface.Step.Export.SveV1.M

public section
namespace IsaWitness.Std.SveV1.Libc
open IsaWitness.ModelIface.Model IsaWitness.Std.Leak
set_option autoImplicit false

theorem liveKey {w : BitVec 32} {k : DeltaKey}
    (site : Site w k) :
    k = .cntb ∨ k = .whilelo ∨ k = .ld1bBi ∨ k = .st1bBi := site.2

end IsaWitness.Std.SveV1.Libc
