/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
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
public import IsaWitness.Base.Interface.Form
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Model.BtiStep` that ModelFacts
statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.BtiStep
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
@[expose]
def decodePrefix (see : Int) (ks : List Nat) (p : Prog) : Prog :=
  .setRegs (fun _ => Register.SEE.set see) seeFootprint <| bumps ks p

variable {F : Type}
@[expose]
def caseOff (E : ExecSpec F) (see : Int) (ks : List Nat) : Case F where
  ctx := [.feature .FEAT_BTI false]
  prog _ _ x := decodePrefix see ks (E.prog x)

@[expose]
def caseOn (E : ExecSpec F) (see : Int) (ks : List Nat) : Case F where
  ctx := [.feature .FEAT_BTI true]
  prog _ _ x := decodePrefix see ks <|
    .test btiFault (.call (fun s => .exc (.branchTargetException (pcBits s))) fun _ => E.prog x)
        (E.prog x)

@[expose]
def cases (E : ExecSpec F) (see : Int) (ks : List Nat) : List (Case F) := [caseOff E see ks, caseOn
    E see ks]

/-- (D661) The proof components of `spec`: supplied by Core.P, and to Arch by `ForArch`. -/
class SpecProofs : Prop where
  sat : ∀ {F : Type} (f : Form) (hidx : -1 < f.seeIndex) (hfl : f.seeFloor = none) (E : ExecSpec F)
    (see : Int) (ks : List Nat), ∀ c ∈ cases E see ks, ∃ s : State, UserReady f s ∧ c.ctx.Holds
        s.regs
  covers : ∀ {F : Type} (f : Form) (E : ExecSpec F) (see : Int) (ks : List Nat) (s : State),
    UserReady f s → ∃ c ∈ cases E see ks, c.ctx.Holds s.regs
  reads_ok : ∀ {F : Type} (E : ExecSpec F) (see : Int) (ks : List Nat),
    ∀ c ∈ cases E see ks, ∀ (real : Type) [SailReal real] (x : F), (c.prog real x).Reads E.reads

/-- The FormSpec of a form in this shape. -/
@[expose]
noncomputable def spec [P : SpecProofs] {f : Form} (E : ExecSpec F) (ks : List Nat) (enc : F →
    BitVec 32)
    (encode_mask : ∀ x, enc x &&& f.mask = f.value) (encode_inj : Function.Injective enc)
    (encode_onto : ∀ w, w &&& f.mask = f.value → (∀ c ∈ f.reserved, w &&& c.1 ≠ c.2) → ∃ x, enc x =
        w)
    (hidx : -1 < f.seeIndex) (hfl : f.seeFloor = none) : FormSpec f where
  Fields := F
  encode := enc
  encode_mask := encode_mask
  encode_inj := encode_inj
  encode_onto := encode_onto
  cases := cases E f.seeIndex ks
  sat := P.sat f hidx hfl E f.seeIndex ks
  covers := P.covers f E f.seeIndex ks
  reads := E.reads
  reads_ok := P.reads_ok E f.seeIndex ks
  lawful_fp := fun h => absurd h Bool.false_ne_true

end IsaWitness.Std.BtiStep
