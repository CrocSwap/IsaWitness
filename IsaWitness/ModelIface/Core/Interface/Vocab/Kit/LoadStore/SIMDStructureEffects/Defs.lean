/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.LoadStore.SIMDFPEffects.Defs

@[expose] public noncomputable section

/-! Vocabulary moved from Core.P `Kit.LoadStore.SIMDStructureEffects.Defs` with the same names (D821/D822/D825):
shared by Core.P and Step. -/
open IsaWitness.Std.SimdAccess
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem
open IsaWitness.Std.Forms.ScalarFP (ProgramEffects)
set_option autoImplicit false

namespace IsaWitness.Std.LdstKit
def structureCalls (load : Bool) : List CallKind := .takeException :: vectorCalls load
end IsaWitness.Std.LdstKit

namespace IsaWitness.Std.LdstKit
def structureChoices (load : Bool) : List Nat := [721, 137, 6] ++ vectorChoices load
end IsaWitness.Std.LdstKit
