/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
import IsaWitness.ModelIface.Arch.Translate.Internal.PropsUpd

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.PropsUpd
set_option autoImplicit false

theorem walkFrom_leaf_aligned :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] (c : IsaWitness.Std.Translate.Cfg)
      (m : IsaWitness.Std.Translate.PhysMem) (va : BitVec (64 : Nat)) (fuel level base : Nat)
      (t : IsaWitness.Std.Translate.TablePerms) (l a : Nat) (d : BitVec (64 : Nat))
      (t' : IsaWitness.Std.Translate.TablePerms),
      Eq.{1} (HMod.hMod.{0, 0, 0} base (8 : Nat)) (0 : Nat) →
        Eq.{1} (Prod.snd.{0, 0} (c.walkFrom m va fuel level base t))
            (Except.ok.{0, 0} (Prod.mk.{0, 0} l (Prod.mk.{0, 0} a (Prod.mk.{0, 0} d t')))) →
          Eq.{1} (HMod.hMod.{0, 0, 0} a (8 : Nat)) (0 : Nat) :=
  @_root_.IsaWitness.Std.Translate.walkFrom_leaf_aligned

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.PropsUpd
