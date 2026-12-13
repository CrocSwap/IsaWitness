/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Arch.Interface.Translate.Props
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public section
noncomputable section

/-! Signed text (vocabulary.lean.txt, section IsaWitness.Std.Arch.Translate.Defs.PropsUpd); body
  verbatim (D593). Re-rooted per NAMEMAP (D591/D592). -/

namespace IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model

/-- Two descriptors agreeing on every bit but AF (10) and AP[2] (7). -/
def FlagsOnly (d d' : BitVec 64) : Prop := ∀ k, k ≠ 7 → k ≠ 10 → d'.toNat.testBit k =
    d.toNat.testBit k


end IsaWitness.Std.Translate
