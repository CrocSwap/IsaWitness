/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Base.Interface.Run
import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema

@[expose] public section

/-!
# Running effect programs: equation lemmas

State-passing equations for `Prog.run`, one per constructor, tagged `@[simp]`, so that a run can be
evaluated by rewriting without unfolding the monad.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std
set_option autoImplicit false
noncomputable section

theorem skipState_regs (ks : List Nat) (s : State) : (skipState ks s).regs = s.regs := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih _

theorem occLabel_run (site : Nat) (s : State) :
    (PreSail.occLabel site : SailM ChoiceLabel) s = .ok (nextLabel site s) (bumpState site s) := rfl

theorem skipSites_run (ks : List Nat) (s : State) : skipSites ks s = .ok () (skipState ks s) := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih =>
    simp only [skipSites, skipState, List.foldl, bind, EStateM.bind, occLabel_run]
    exact ih _

namespace Prog

@[simp] theorem run_done (s : State) : Prog.done.run s = .ok () s := rfl

@[simp] theorem run_setRegs (g : State → Regs → Regs) (fp : Footprint) (k : Prog)
    (s : State) : (Prog.setRegs g fp k).run s = k.run { s with regs := g s s.regs } := rfl

@[simp] theorem run_bump (site : Nat) (k : Prog) (s : State) :
    (Prog.bump site k).run s = k.run (bumpState site s) := rfl

@[simp] theorem run_skip (ks : Regs → List Nat) (k : Prog) (s : State) :
    (Prog.skip ks k).run s = k.run (skipState (ks s.regs) s) := by
  simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      skipSites_run]

@[simp] theorem run_peek {α : Type} (f : Regs → α) (k : α → Prog) (s : State) :
    (Prog.peek f k).run s = (k (f s.regs)).run s := by
  simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]

@[simp] theorem run_choose {α : Type} (site : Nat) (u : Undef α) (k : α → Prog) (s : State) :
    (Prog.choose site u k).run s =
      match u.run (nextLabel site s) (bumpState site s) with
      | .ok v s' => (k v).run s'
      | .error e s' => .error e s' := by
  have hl := occLabel_run site s
  rcases h : u.run (nextLabel site s) (bumpState site s) with ⟨v, s'⟩ | ⟨e, s'⟩ <;>
    simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
        EStateM.pure, hl, h]

@[simp] theorem run_test (c : State → Bool) (t e : Prog) (s : State) :
    (Prog.test c t e).run s = if c s then t.run s else e.run s := by
  cases h : c s <;> simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get, pure, EStateM.pure, h] <;> rfl

@[simp] theorem run_call {α : Type} (c : State → Call α) (k : α → Prog) (s : State) :
    (Prog.call c k).run s =
      match (c s).run s with
      | .ok v s' => (k v).run s'
      | .error e s' => .error e s' := by
  rcases h : (c s).run s with ⟨v,
      s'⟩ | ⟨e, s'⟩ <;> simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
              EStateM.get, pure, EStateM.pure, h]

@[simp] theorem run_raise (e : State → ArmFull.exception) (s : State) :
    (Prog.raise e).run s = .error (.User (e s)) s := rfl

end Prog

end
end IsaWitness.Std

