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
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases.Defs
public import IsaWitness.Base.Interface.Form
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Kit.EodCases` that ModelFacts statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.EodCases
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.BtiStep
set_option autoImplicit false
variable {F : Type}
/-- (D661) The proof components of `spec`: supplied by Core.P, and to Arch by `ForArch`. -/
class SpecProofs : Prop where
  sat : ∀ {F : Type} (f : Form) (hidx : -1 < f.seeIndex) (hfl : f.seeFloor = none)
    (D : Bool → F → Prog) (see : Int) (ks : List Nat),
    ∀ c ∈ cases D see ks, ∃ s : State, UserReady f s ∧ c.ctx.Holds s.regs
  covers : ∀ {F : Type} (f : Form) (D : Bool → F → Prog) (see : Int) (ks : List Nat) (s : State),
    UserReady f s → ∃ c ∈ cases D see ks, c.ctx.Holds s.regs
  reads_ok : ∀ {F : Type} (D : Bool → F → Prog) (see : Int) (ks : List Nat) (ls : List Loc),
    (∀ b x, (D b x).Reads ls) →
    ∀ c ∈ cases D see ks, ∀ (real : Type) [SailReal real] (x : F), (c.prog real x).Reads ls

/-- The FormSpec of a form in this shape. -/
@[expose]
noncomputable def spec [P : SpecProofs] {f : Form} (D : Bool → F → Prog) (ks : List Nat) (ls : List Loc)
    (hD : ∀ b x, (D b x).Reads ls) (enc : F → BitVec 32)
    (encode_mask : ∀ x, enc x &&& f.mask = f.value) (encode_inj : Function.Injective enc)
    (encode_onto : ∀ w, w &&& f.mask = f.value → (∀ c ∈ f.reserved, w &&& c.1 ≠ c.2) → ∃ x, enc x = w)
    (hidx : -1 < f.seeIndex) (hfl : f.seeFloor = none) : FormSpec f where
  Fields := F
  encode := enc
  encode_mask := encode_mask
  encode_inj := encode_inj
  encode_onto := encode_onto
  cases := cases D f.seeIndex ks
  sat := P.sat f hidx hfl D f.seeIndex ks
  covers := P.covers f D f.seeIndex ks
  reads := ls
  reads_ok := P.reads_ok D f.seeIndex ks ls hD
  lawful_fp := by first | (intro h; exact absurd h Bool.false_ne_true) | decide

end IsaWitness.Std.EodCases
