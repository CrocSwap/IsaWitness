/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Defs.TranslateFeatures
import IsaWitness.ModelIface.Arch.Memory.Defs.TranslateFeatures
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-!
# Memory: the features address translation reads (store package item F, wmm-1)

`translateFeatures` lists every architectural feature whose `IsFeatureImplemented` result
`AArch64_TranslateAddress` can read, transitively: the closure of the model functions it calls (1297
functions,
by `Expr.getUsedConstants` from `ArmFull.Functions.AArch64_TranslateAddress`, not descending through
the
`Feature` encoding functions), 78 features. Each is paired with its GB10 value, so
`TranslateFeatureHyps` is the
explicit feature-hypothesis list under which the translation lemmas are instantiated on GB10. Three
groups are
already pinned by `InScope` / `cfgAt`: `FEAT_AA64EL0 = true` (`InScope.aa64el0`), `FEAT_AA32EL1..3 =
false`
(EL0 in AArch64, `InScope.noA32`), and `FEAT_RME = false` (`cfgAt`'s `need (!rme)`).
The chip side (`IsaWitness.Chip.GB10.TranslateFeatures`) checks the GB10 profile against the list in
the kernel.
-/

namespace IsaWitness.Std.Mem
open ArmFull IsaWitness.Std

theorem translateFeatures_length : translateFeatures.length = 78 := rfl

theorem translateFeatureHyps_of_ok {r : Regs} (h : translateFeaturesOk r = true) :
    TranslateFeatureHyps r := by
  intro p hp
  unfold translateFeaturesOk at h
  have := List.all_eq_true.mp h p hp
  simpa using this

end IsaWitness.Std.Mem
