/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.RestoreCompose
@[expose] public section
/-!
# IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreComposeMono

[F], D821/C2f: additive ArchFacts export for `restore_trans` and `restore_frame_mono` from
`Arch.Exception.Internal.RestoreCompose` (separate module so frozen `RestoreCompose` is untouched).
-/

namespace IsaWitness.Std.Exception
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg
set_option autoImplicit false in
/-- Additional facts from `Arch.Exception.Internal.RestoreCompose` (verbatim statements). -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts [hMF :
    IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  restore_trans : ∀ {B : List Loc} (hB : B.Pairwise Disj) (a b c : ArmFull.Regs),
      Footprint.restore B a b = a → Footprint.restore B b c = b → Footprint.restore B a c = a
  restore_frame_mono : ∀ {A B : Footprint} (h : A ⊆ B) {a b : ArmFull.Regs},
      Footprint.restore A a b = a → Footprint.restore B a b = a
end IsaWitness.Std.Exception
