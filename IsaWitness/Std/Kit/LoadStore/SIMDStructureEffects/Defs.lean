/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.LoadStore.SIMDStructure
public import IsaWitness.Std.Kit.LoadStore.SIMDFPReads
public import IsaWitness.Std.Kit.LoadStore.SIMDFPEffects

@[expose] public section

/-! Read and behavioral footprints of all ordered element actions in a SIMD structure transfer. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.ScalarFP (ProgramEffects)
set_option autoImplicit false

namespace IsaWitness.Std.LdstKit

def structureCalls (load : Bool) : List CallKind := .takeException :: vectorCalls load
def structureChoices (load : Bool) : List Nat := [721, 137, 6] ++ vectorChoices load

abbrev StructureEffects (load : Bool) (p : Prog) : Prop :=
  ProgramEffects (vectorWrites load) (structureCalls load) (structureChoices load) p

end IsaWitness.Std.LdstKit
