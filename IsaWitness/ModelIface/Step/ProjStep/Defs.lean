/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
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
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Copy
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm.Field
public import IsaWitness.ModelIface.Step.Kit.UserView.Liftable
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-!
# The generic projection theorem for effect programs, over any call interpretation

`Prog.runWith H` runs an effect program with the calls interpreted by `H`; `Prog.run` is the
    instance
`H := Call.run` (Sail's sequential semantics), `Prog.run_eq_runWith`. `projStep` is stated for an
    arbitrary
interpretation `I : Interp V cs`
    (a handler with congruence facts for the allowed call kinds `cs`, relative to a
relation `M` on the non-register
    state): two runs of a program from states that agree on the registers `V` and are
`M`-related end with equal values or equal errors, agree on `V` and are `M`-related. The weak-memory
    layer plugs in a
different `Interp` without touching the per-form facts; the sequential memory through the Translate
    view is one
instance.

Hypotheses on the program: it reads only `R ⊆ V` (`Prog.Reads`, schema), writes only `W` with
    `OverlapOK V W`
(`Prog.Writes`), and calls only kinds in `cs` (`Prog.Calls`). The proof is one induction over the
    program.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg
set_option autoImplicit false
noncomputable section

/-- An interpretation of the call vocabulary. -/
abbrev Handler := ∀ {α : Type}, Call α → SailM α

/-- A run with the calls interpreted by `H` (state-passing form). -/
def Prog.runWith (H : Handler) : Prog → State → EStateM.Result (Sail.Error exception) State Unit
  | .done, s => .ok () s
  | .setRegs g _ _ k, s => Prog.runWith H k { s with regs := g s s.regs }
  | .bump site k, s => Prog.runWith H k (bumpState site s)
  | .skip ks k, s => Prog.runWith H k (skipState (ks s.regs) s)
  | .peek f k, s => Prog.runWith H (k (f s.regs)) s
  | .choose site u k, s =>
    match u.run (nextLabel site s) (bumpState site s) with
    | .ok v s' => Prog.runWith H (k v) s'
    | .error e s' => .error e s'
  | .test c t e, s => if c s then Prog.runWith H t s else Prog.runWith H e s
  | .call c k, s =>
    match H (c s) s with
    | .ok v s' => Prog.runWith H (k v) s'
    | .error e s' => .error e s'
  | .raise e, s => .error (.User (e s)) s

/-- Related results: equal values (or equal errors), registers agreeing on `V`, non-register state
    `M`-related. -/
def ResRel {α : Type} (V : List Loc) (M : State → State → Prop) :
    EStateM.Result (Sail.Error exception) State α → EStateM.Result (Sail.Error exception) State α →
        Prop
  | .ok v t, .ok v' t' => v = v' ∧ Agree V t.regs t'.regs ∧ M t t'
  | .error e t, .error e' t' => e = e' ∧ Agree V t.regs t'.regs ∧ M t t'
  | _, _ => False

/-- An interpretation with its congruence facts: `M` relates the non-register state (memory under
    the view, draw
state, ...); register updates and draw-site advances keep it; draws and the allowed calls are congruent. -/
structure Interp (V : List Loc) (cs : List CallKind) where
  H : Handler
  M : State → State → Prop
  M_regs : ∀ s s' (x y : Regs), M s s' → M { s with regs := x } { s' with regs := y }
  M_bump : ∀ site s s', M s s' → M (bumpState site s) (bumpState site s') ∧ nextLabel site s =
      nextLabel site s'
  M_skip : ∀ ks s s', M s s' → M (skipState ks s) (skipState ks s')
  undef : ∀ {α : Type} (u : Undef α) (l : ChoiceLabel) (s s' : State), Agree V s.regs s'.regs → M s
      s' →
    ResRel V M (u.run l s) (u.run l s')
  call : ∀ {α : Type} (c : Call α), c.kind ∈ cs → ∀ s s' : State, Agree V s.regs s'.regs → M s s' →
    ResRel V M (H c s) (H c s')

end
end IsaWitness.Std.UserView

