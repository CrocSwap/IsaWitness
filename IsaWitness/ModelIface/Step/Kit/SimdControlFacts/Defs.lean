/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnable
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnable.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLengthQuery
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLengthQuery.Defs
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! Compositional program facts for SIMD control wrappers, quantified over their continuations. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdAccess
set_option autoImplicit false

namespace IsaWitness.Std.SimdControlFacts

/-- A fact preserved by a test and by advancement of an unused draw. -/
structure ControlClosed (P : Prog → Prop) : Prop where
  test : ∀ {test yes no}, P yes → P no → P (.test test yes no)
  bump : ∀ {site k}, P k → P (.bump site k)

variable {P : Prog → Prop}

end IsaWitness.Std.SimdControlFacts
