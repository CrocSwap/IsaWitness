/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.View

@[expose] public noncomputable section
namespace IsaWitness.Release.Export.ReadReadyView
open IsaWitness.Std IsaWitness.Std.Translate
set_option autoImplicit false

/-- The leaf of the EL0 data read of `x` is not Device memory: its attributes (the MAIR entry the
descriptor's AttrIndx selects, `Cfg.attrs`) are Normal. -/
def NormalLeaf (s : State) (x : BitVec 64) : Prop :=
  ∀ (c : Translate.Cfg), cfgAt s x = some c →
    ∀ (level a : Nat) (d : BitVec 64) (t : TablePerms),
      (translate c (memOf s) ⟨false, true, false, true⟩ x).leaf = some (level, a, d, t) →
        (c.attrs ⟨false, true, false, true⟩ d.toNat).device = false

end IsaWitness.Release.Export.ReadReadyView
