/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema

@[expose] public noncomputable section

/-!
# Draws read the choice state only

A draw is pure (`Undef.Pure`) when it succeeds from any state and leaves the state unchanged: it
reads the oracle at
its label and nothing else. Every draw is pure under its side condition `Undef.Safe` (`undef_pure`).
A `choose`
node with a pure draw whose value is unused is exactly the `bump` of its site.
-/

namespace IsaWitness.Std
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

/-- Every draw is pure under its side condition `Undef.Safe`. -/
theorem undef_pure {α : Type} (u : Undef α) (h : u.Safe) : u.Pure := by
  intro l s
  cases u with
  | model g => exact h l s
  | range lo hi =>
    have h' : lo ≤ hi := h
    exact ⟨_, by
        simp [Undef.run, PreSail.undefined_range_at, h', PreSail.chooseAt, bind, EStateM.bind, pure,
      EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get]; rfl⟩
  | _ => exact ⟨_, rfl⟩

/-- A `choose` whose value is unused is the `bump` of its site. -/
theorem bump_eq {α : Type} (site : Nat) (u : Undef α) (hu : u.Pure) (k : Prog) :
    (Prog.choose site u (fun _ => k)).run = (Prog.bump site k).run := by
  funext s
  show ((PreSail.occLabel site : SailM ChoiceLabel) >>= fun l =>
      u.run l >>= fun v => (fun _ => k) v |>.run) s =
    ((PreSail.occLabel site : SailM ChoiceLabel) >>= fun _ => k.run) s
  rcases h : (PreSail.occLabel site : SailM ChoiceLabel) s with ⟨l, s1⟩ | ⟨e, s1⟩
  · obtain ⟨v, hv⟩ := hu l s1
    simp only [bind, EStateM.bind, h, hv]
  · simp only [bind, EStateM.bind, h]


end IsaWitness.Std
