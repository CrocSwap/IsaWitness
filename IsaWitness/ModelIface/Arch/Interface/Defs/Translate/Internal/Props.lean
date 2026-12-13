/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Arch.Interface.Translate.Props
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10 `IsaWitness.Std.Arch.Translate.Internal.Props` that
ArchFacts statements
mention, verbatim; split out by splitArchDefs.py. The theorems stay in `Arch` beside them. -/

namespace IsaWitness.Std.Translate
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
/-- P1 (read set / locality): a translation depends on memory only through the descriptors it reads.
(Two model
states with the same configuration and the same bytes at those reads therefore translate alike,
through
`TranslateEquiv`.) -/
def ReadSetLocal : Prop :=
  ∀ (c : Cfg) (acc : Access) (va : BitVec 64) (m m' : PhysMem),
    AgreeOn (translate c m acc va).reads m m' → translate c m' acc va = translate c m acc va

end IsaWitness.Std.Translate
