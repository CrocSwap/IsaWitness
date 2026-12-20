/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Builders
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.SveNfLeaves
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.DcLeaves
public noncomputable section
/-!
# D2731 / D2739: Hook `AArch64_TranslateAddress` into `Origins.Gen`

Covers all EL0 `GPR`/`IFETCH`/`ASIMD`/`SVE` (including SVE `LDNF1`/`LDFF1` `.nonfault`/`.firstfault`).
Aligned `DC`/`IC`/`DCZero` translations are handled via `orig_translateAddress_dc`.
-/

open ArmFull ArmFull.Functions
open IsaWitness.Std.MemModel.Bridge.WalkDisj
open IsaWitness.ModelIface.Arch.Interface.OriginsSupply.Origins

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Gen.ArmFull.Functions

theorem AArch64_TranslateAddress (va : BitVec 64) (acc : AccessDescriptor)
    (aligned : Bool) (size : Int) (hacc : accInScopeNFB' acc = true) :
    Orig OEL0 OEL0 (ArmFull.Functions.AArch64_TranslateAddress va acc aligned size) :=
  orig_translateAddress_nf hNF va acc aligned size (by
    simp only [accInScopeNFB', accInScopeNFB, translateKindB, Bool.and_eq_true] at hacc ⊢
    exact hacc)

end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Gen.ArmFull.Functions
