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
# IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreCompose

[F], D821: additive ArchFacts export for `Arch.Exception.Internal.RestoreCompose`.
-/

namespace IsaWitness.Std.Exception
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg
set_option autoImplicit false in
/-- Facts restated from `Arch.Exception.Internal.RestoreCompose` (verbatim statements). -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts [hMF :
    IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  restore_append : ∀ (A B : List Loc) (a r : ArmFull.Regs),
      Footprint.restore (A ++ B) a r = Footprint.restore B a (Footprint.restore A a r)
  restore_perm : ∀ {A B : List Loc} (hp : A.Perm B) (hA : A.Pairwise Disj) (a r : ArmFull.Regs),
      Footprint.restore A a r = Footprint.restore B a r
end IsaWitness.Std.Exception
