/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.SideSyncGen
public noncomputable section
/-!
# D2731: `SideSync` for `AArch64_TranslateAddress`

Proves `SideSync (AArch64_TranslateAddress va acc aligned size)` over the entire call cone of
`AArch64_TranslateAddress`, with zero sorry and zero non-standard axioms.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.WalkDisj

set_option Elab.async false
set_option maxRecDepth 100000
set_option autoImplicit false

#ss_direct_range ArmFull.Functions.AArch64_TranslateAddress 0 100000

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj

theorem translateAddress_sideSync (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool)
    (size : Int) :
    SideSync (AArch64_TranslateAddress va acc aligned size) :=
  SSDirect.ArmFull.Functions.AArch64_TranslateAddress va acc aligned size

end IsaWitness.Std.MemModel.Bridge.WalkDisj
