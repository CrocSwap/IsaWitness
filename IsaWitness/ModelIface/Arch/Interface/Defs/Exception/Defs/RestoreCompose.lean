/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10 `IsaWitness.Std.Arch.Exception.Defs.RestoreCompose` that
ArchFacts statements
mention, verbatim; split out by splitArchDefs.py. The theorems stay in `Arch` beside them. -/

namespace IsaWitness.Std.Exception
open IsaWitness.Std
open IsaWitness.Std.UserView.LocAlg
set_option autoImplicit false
/-- Two locations are disjoint in both directions. -/
def Disj (l l' : Loc) : Prop := overlap l l' = false ∧ overlap l' l = false

end IsaWitness.Std.Exception
