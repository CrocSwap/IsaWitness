/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.S3V2.RunOK
public import IsaWitness.Base.Interface.FormValid

/-! # Shared program equations for error and retry paths. -/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle.Proof.S3V2

namespace IsaWitness.Cycle.Proof.User.Effects
set_option autoImplicit false

theorem undef_pure_l2 {α : Type} (u : Undef α) (hu : u.Safe)
    (l : ChoiceLabel) (s : State) : ∃ v, u.run l s = .ok v s := by
  cases u with
  | bits _ => exact ⟨_, rfl⟩
  | bool => exact ⟨_, rfl⟩
  | int => exact ⟨_, rfl⟩
  | nat => exact ⟨_, rfl⟩
  | range lo hi =>
    change lo ≤ hi at hu
    simp only [Undef.run, PreSail.undefined_range_at, hu, ↓reduceIte, bind, EStateM.bind, pure,
      EStateM.pure, PreSail.chooseAt]
    exact ⟨_, rfl⟩
  | real => exact ⟨_, rfl⟩
  | model _ => exact hu l s

theorem run_setRegs_l2 (g : State → Regs → Regs) (fp : Footprint) (k : Prog) (s : State) :
    (Prog.setRegs g fp k).run s = k.run { s with regs := g s s.regs } := rfl

theorem run_bump_l2 (site : Nat) (k : Prog) (s : State) :
    (Prog.bump site k).run s = k.run (bumpState site s) := rfl

theorem run_skip_l2 (ks : Regs → List Nat) (k : Prog) (s : State) :
    (Prog.skip ks k).run s = k.run (skipState (ks s.regs) s) := by
  change (EStateM.bind (skipSites (ks s.regs)) (fun _ => k.run) s) = _
  suffices ∀ (sites : List Nat) (u : State),
      EStateM.bind (skipSites sites) (fun _ => k.run) u = k.run (skipState sites u) from
    this (ks s.regs) s
  intro sites
  induction sites with
  | nil => intro u; rfl
  | cons n ns ih => intro u; exact ih (bumpState n u)

theorem run_peek_l2 {α : Type} (f : Regs → α) (k : α → Prog) (s : State) :
    (Prog.peek f k).run s = (k (f s.regs)).run s := rfl

theorem run_choose_l2 {α : Type} (site : Nat) (u : Undef α) (k : α → Prog) (s : State) :
    (Prog.choose site u k).run s =
      EStateM.bind (u.run (nextLabel site s)) (fun v => (k v).run) (bumpState site s) := rfl

theorem run_test_l2 (c : State → Bool) (t e : Prog) (s : State) :
    (Prog.test c t e).run s = if c s then t.run s else e.run s := by
  simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
  cases c s <;> rfl

end IsaWitness.Cycle.Proof.User.Effects
