/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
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

def DecodeEq (enc : F → BitVec 32) (body : F → SailM Unit) (reject : F → Bool)
    (see : Int) (ks : List Nat) : Prop :=
  ∀ (real : Type) [SailReal real] (x : F) (pc : Int) (s : State),
    (Register.SEE.get s.regs <b see) = true →
    __DecodeA64 (real := real) pc (enc x) s =
      (if reject x then sailThrow (.Error_Undefined ())
       else EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => body x))
        (bumpsState ks { s with regs := Register.SEE.set see s.regs })

def undef : Prog := .raise (fun _ => .Error_Undefined ())

def afterDecode (E : ExecSpec F) (bti : Bool) (x : F) : Prog :=
  if bti then
    .test btiFault (.call (fun s => .exc (.branchTargetException (pcBits s))) fun _ => E.prog x)
        (E.prog x)
  else E.prog x

def formCase (E : ExecSpec F) (reject : F → Bool) (see : Int) (ks : List Nat)
    (bti : Bool) : Case F where
  ctx := [.feature .FEAT_BTI bti]
  prog _ _ x := decodePrefix see ks (if reject x then undef else afterDecode E bti x)

def cases (E : ExecSpec F) (reject : F → Bool) (see : Int) (ks : List Nat) : List (Case F) :=
  [formCase E reject see ks false, formCase E reject see ks true]

end IsaWitness.Std.GuardedBtiStep
