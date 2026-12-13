/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Form
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Kit.EodCases.Defs` that ModelFacts
statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.EodCases
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.BtiStep
set_option autoImplicit false
/-- The branch-target exception, then (never reached) `k`. -/
@[expose]
def bteCall (k : Prog) : Prog := .call (fun s => .exc (.branchTargetException (pcBits s))) fun _ =>
    k

/-- The end-of-decode check: with FEAT_BTI, the branch-target check. -/
@[expose]
def eodW (bti : Bool) (k : Prog) : Prog := if bti then .test btiFault (bteCall k) k else k

variable {F : Type}
@[expose]
def caseB (D : Bool → F → Prog) (see : Int) (ks : List Nat) (b : Bool) : Case F where
  ctx := [.feature .FEAT_BTI b]
  prog _ _ x := decodePrefix see ks (D b x)

@[expose]
def cases (D : Bool → F → Prog) (see : Int) (ks : List Nat) : List (Case F) :=
  [caseB D see ks false, caseB D see ks true]

end IsaWitness.Std.EodCases
