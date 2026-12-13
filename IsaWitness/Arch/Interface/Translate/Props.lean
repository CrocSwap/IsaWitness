/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public section
noncomputable section

/-! Signed text (vocabulary.lean.txt, section IsaWitness.Std.Arch.Translate.Internal.Props); body
  verbatim (D593). Re-rooted per NAMEMAP (D591/D592). -/

namespace IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model

/-- Two memories agree on the 8 bytes at each of the addresses. -/
def AgreeOn (as : List Nat) (m m' : PhysMem) : Prop := ∀ a ∈ as, ∀ i < 8, m (a + i) = m' (a + i)


end IsaWitness.Std.Translate
