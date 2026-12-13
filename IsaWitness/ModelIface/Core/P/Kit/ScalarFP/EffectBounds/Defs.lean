/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ScalarFP.EffectBounds.Defs
public import IsaWitness.ModelIface.Core.P.Model.SimdAccess

@[expose] public noncomputable section

/-! Compositional write, call and draw-site bounds for scalar FP control programs. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdAccess
set_option autoImplicit false

namespace IsaWitness.Std.Forms.ScalarFP


namespace ProgramEffects

variable {ws : List Loc} {cs : List CallKind} {ks : List Nat}

end ProgramEffects
end IsaWitness.Std.Forms.ScalarFP
