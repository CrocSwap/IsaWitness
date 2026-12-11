/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.LoadStore.SIMDFPEffects
public import IsaWitness.Std.Kit.LoadStore.SIMDFPPairLoad
public import IsaWitness.Std.Kit.BtiEffects

@[expose] public section

/-! Static call, choice and register-write bounds of the SIMD/FP pair programs. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.ScalarFP (ProgramEffects)
set_option autoImplicit false

namespace IsaWitness.Std.LdstKit

def pairWrites (mode : VectorPairAddressing) (load : Bool) : List Loc :=
  vectorWrites load ++ if mode.writeback then spFp ++ BtiStep.allGprs else []

def pairChoices (load : Bool) : List Nat := if load then [1197, 769, 514, 6] else [769]

abbrev PairEffects (mode : VectorPairAddressing) (load : Bool) (p : Prog) : Prop :=
  ProgramEffects (pairWrites mode load)
    (if load then .branchTargetException :: vectorCalls load else vectorCalls load) (pairChoices load) p

end IsaWitness.Std.LdstKit
