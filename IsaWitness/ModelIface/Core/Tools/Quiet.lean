/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import ArmFull
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws

/-! `quiet_tac` and the `Quiet` lemmas it applies, as model tooling [T] (C2t), so that model-interface
namespaces other than Arch (Step) can use them. Verbatim from `Arch.Translate.Internal.Draws`; the lemmas
live in their own namespace so they never clash with the private Arch copies. -/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Kit.Tools.Quiet

theorem pure {α : Type} (v : α) : Quiet (Pure.pure v : SailM α) := fun _ => ⟨v, rfl⟩

theorem bind {α β : Type} {x : SailM α} {f : α → SailM β} (hx : Quiet x) (hf : ∀ a, Quiet (f a)) :
    Quiet (x >>= f) := by
  intro t
  obtain ⟨a, ha⟩ := hx t
  obtain ⟨b, hb⟩ := hf a t
  exact ⟨b, by simp only [Bind.bind, EStateM.bind, ha, hb]⟩

theorem chooseAt (p : Primitive) (l : ChoiceLabel) :
    Quiet (PreSail.chooseAt p l : SailM p.reflect) := by
  intro t
  refine ⟨oracleChoiceSource.chooseAt p l t.choiceState, ?_⟩
  simp only [PreSail.chooseAt, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
    Pure.pure, EStateM.pure]

theorem pick {α : Type} (l : ChoiceLabel) (a : α) (as : List α) :
    Quiet (PreSail.internal_pick_at l (a :: as) : SailM α) := by
  simp only [PreSail.internal_pick_at]
  exact bind (chooseAt _ _) fun _ => pure _

theorem bv (l : ChoiceLabel) (n : Nat) : Quiet (undefined_bitvector_at l n : SailM (BitVec n)) := by
  simp only [undefined_bitvector_at, PreSail.undefined_bitvector_at]
  exact chooseAt _ _

theorem intAt (l : ChoiceLabel) : Quiet (undefined_int_at l () : SailM Int) := by
  simp only [undefined_int_at, PreSail.undefined_int_at]
  exact chooseAt _ _

theorem fullAddress (l : ChoiceLabel) : Quiet (undefined_FullAddress l ()) := by
  unfold undefined_FullAddress undefined_PASpace
  exact bind (pick _ _ _) fun _ => bind (bv _ _) fun _ => pure _

theorem boolAt (l : ChoiceLabel) : Quiet (undefined_bool_at l () : SailM Bool) := by
  simp only [undefined_bool_at, PreSail.undefined_bool_at]
  exact chooseAt _ _

end IsaWitness.Std.Kit.Tools.Quiet

/-- Composes `Quiet` through binds of oracle draws. -/
macro "quiet_tac" : tactic => `(tactic| repeat (first
  | exact IsaWitness.Std.Kit.Tools.Quiet.pure _ | exact IsaWitness.Std.Kit.Tools.Quiet.bv _ _
  | exact IsaWitness.Std.Kit.Tools.Quiet.intAt _ | exact IsaWitness.Std.Kit.Tools.Quiet.boolAt _
  | exact IsaWitness.Std.Kit.Tools.Quiet.pick _ _ _
  | exact IsaWitness.Std.Kit.Tools.Quiet.fullAddress _
  | exact IsaWitness.Std.Kit.Tools.Quiet.chooseAt _ _
  | refine IsaWitness.Std.Kit.Tools.Quiet.bind ?_ (fun _ => ?_)))

/-- Check: the tactic proves a quiet composition. -/
example (l : ChoiceLabel) : Quiet (undefined_TTWState l ()) := by
  unfold undefined_TTWState
  quiet_tac
