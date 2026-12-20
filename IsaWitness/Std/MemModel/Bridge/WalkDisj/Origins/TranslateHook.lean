/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Builders
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.LeafOSee
public noncomputable section
/-!
# D2758: Hook `AArch64_TranslateAddress` (`OrigS OEL0S`) into `Origins.Gen`

Covers all EL0 `GPR`/`IFETCH`/`ASIMD`/`SVE` (including SVE `LDNF1`/`LDFF1` `.nonfault`/`.firstfault`)
and aligned `DC`/`IC`/`DCZero` translations (`accDcB'`).
-/

open ArmFull ArmFull.Functions
open IsaWitness.Std.MemModel.Bridge.WalkDisj
open IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Gen.ArmFull.Functions

theorem AArch64_TranslateAddress (va : BitVec 64) (acc : AccessDescriptor)
    (aligned : Bool) (size : Int) (hacc : accInScopeNFB' acc = true) :
    OrigS OEL0S OEL0S OEL0S (ArmFull.Functions.AArch64_TranslateAddress va acc aligned size) :=
  origS_translateAddress_nf va acc aligned size (by
    simp only [accInScopeNFB', accInScopeNFB, translateKindB, Bool.and_eq_true] at hacc ⊢
    exact hacc)

theorem AArch64_TranslateAddress_dc (va : BitVec 64) (acc : AccessDescriptor)
    (aligned : Bool) (size : Int) (hal : aligned = true) (hacc : accDcB' acc = true) :
    OrigS OEL0S OEL0S OEL0S (_root_.ArmFull.Functions.AArch64_TranslateAddress va acc aligned size) := by
  subst hal
  exact origS_translateAddress_dc va acc size (by
    simp only [accDcB', accDcB, Bool.and_eq_true, Bool.or_eq_true] at hacc ⊢
    exact hacc)

end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Gen.ArmFull.Functions
