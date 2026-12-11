/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.VheWitness
public import IsaWitness.Std.Arch.Memory.Internal.TranslateFeatures

@[expose] public section

/-!
# GB10: the feature hypotheses of address translation hold

The evidence-backed GB10 register file (`vheWitness`, see chip/EVIDENCE.md) satisfies every entry of
`translateFeatures` (store package item F). Checked by the kernel (`decide +kernel`); the Meta-side reduction of the
concrete register file is not used.
-/
open ArmFull IsaWitness.Std IsaWitness.Std.Mem

namespace IsaWitness.Chip.GB10.TranslateFeatures

theorem gb10_translateFeaturesOk : translateFeaturesOk (vheWitness (-1)).regs = true := by decide +kernel

theorem gb10_translateFeatureHyps : TranslateFeatureHyps (vheWitness (-1)).regs :=
  translateFeatureHyps_of_ok gb10_translateFeaturesOk


end IsaWitness.Chip.GB10.TranslateFeatures
