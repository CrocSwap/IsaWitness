/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.Model

public noncomputable section

/-! Feature lookup. `featureAt r f` is the frozen model's Boolean answer for feature `f`: the
`FeatureImpl` slot that `IsFeatureImplemented` reads, addressed by the typed `Feature` enum. -/
open IsaWitness.ModelIface.Model
namespace IsaWitness.Std
open IsaWitness.ModelIface
set_option autoImplicit false
set_option autoImplicit false

/-- The model's implemented-feature bit for `f` in register file `r`. -/
@[expose] def featureAt (r : Regs) (f : Feature) : Bool :=
  r.FeatureImpl[Sail.Int.toNatChecked (num_of_Feature f)]!

/-- State form. -/
abbrev featureAtState (s : State) (f : Feature) : Bool := featureAt s.regs f

end IsaWitness.Std
