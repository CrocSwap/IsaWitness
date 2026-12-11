/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.ScalarFP.Execution
public import IsaWitness.Std.Forms.ScalarFP.LawfulStep
public import IsaWitness.Std.Kit.SimdVectorEffects

public section

/-! Static effect bounds for scalar FP programs and their decoder wrapper. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdAccess IsaWitness.Std.VectorEnable
set_option autoImplicit false

namespace IsaWitness.Std.Forms.ScalarFP

@[expose] def writes : List Loc := .bInt .SEE :: .field .FPSR :: (List.finRange 32).map Loc.z

@[expose] def calls : List CallKind := [.branchTargetException, .fpAccessTrap, .takeException]

@[expose] def choices : List Nat := 6 :: 137 :: 514 :: 721 :: arithmeticChoiceSites

abbrev EffectsOf (p : Prog) : Prop := ProgramEffects writes calls choices p

end IsaWitness.Std.Forms.ScalarFP
