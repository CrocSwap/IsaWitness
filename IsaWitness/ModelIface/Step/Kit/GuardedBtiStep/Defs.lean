/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Step.Interface.Ready

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
@[expose] public section

/-!
A decode may reject an encoding after its draws and before its end-of-decode
check. A failed encoding then raises UNDEFINED independent of BTI. Successful
encodings use the existing BTI step theorem on the subtype of valid fields.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

namespace IsaWitness.Std.GuardedBtiStep

open BtiStep

variable {F : Type}

def undef : Prog := .raise (fun _ => .Error_Undefined ())

def afterDecode (E : ExecSpec F) (bti : Bool) (x : F) : Prog :=
  if bti then
    .test btiFault (.call (fun s => .exc (.branchTargetException (pcBits s))) fun _ => E.prog x) (E.prog x)
  else E.prog x

def formCase (E : ExecSpec F) (reject : F → Bool) (see : Int) (ks : List Nat)
    (bti : Bool) : Case F where
  ctx := [.feature .FEAT_BTI bti]
  prog _ _ x := decodePrefix see ks (if reject x then undef else afterDecode E bti x)

def cases (E : ExecSpec F) (reject : F → Bool) (see : Int) (ks : List Nat) : List (Case F) :=
  [formCase E reject see ks false, formCase E reject see ks true]

end IsaWitness.Std.GuardedBtiStep
