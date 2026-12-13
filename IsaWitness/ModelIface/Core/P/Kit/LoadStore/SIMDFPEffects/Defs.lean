/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPEffects.Defs
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFPLoad
public import IsaWitness.ModelIface.Core.P.Kit.SimdVectorEffects

@[expose] public noncomputable section

/-! Static effects of SIMD/FP load and store programs before adding the decoder's BTI wrapper. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.ScalarFP (ProgramEffects)
set_option autoImplicit false

namespace IsaWitness.Std.LdstKit



@[expose]
def vectorChoices (load : Bool) : List Nat := if load then [769, 514] else [769]

abbrev VectorEffects (load : Bool) (p : Prog) : Prop :=
  ProgramEffects (vectorWrites load) (vectorCalls load) (vectorChoices load) p

end IsaWitness.Std.LdstKit
