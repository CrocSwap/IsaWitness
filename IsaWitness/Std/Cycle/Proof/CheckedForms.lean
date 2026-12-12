/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.SimpleErrorForm
public import IsaWitness.Std.Cycle.Proof.ErrorOrderAuto
import all IsaWitness.Std.Base.Inventory.Defs
open Sail ArmFull IsaWitness.Std
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

/-- Indexed by forms so the list can be used to prune the remaining case split. -/
@[expose] def CheckedForms (fs : List Form) : Prop :=
  ∀ f ∈ fs, ∀ w : FormWitness f, fullInventory f = some w → SimpleErrorForm w

theorem CheckedForms.nil : CheckedForms [] := fun _ h => nomatch h

-- CORE: the inventory selects one witness, including its dependent field type.
theorem CheckedForms.cons {f : Form} (w : FormWitness f) {fs : List Form}
    (eq : fullInventory f = some w) (h : SimpleErrorForm w) (rest : CheckedForms fs) :
    CheckedForms (f :: fs) := by
  intro g hg v hv
  rcases List.mem_cons.mp hg with rfl | tail
  · obtain rfl := Option.some.inj (eq.symm.trans hv)
    exact h
  · exact rest _ tail _ hv

theorem CheckedForms.append {fs gs : List Form} (a : CheckedForms fs) (b : CheckedForms gs) :
    CheckedForms (fs ++ gs) :=
  fun f h => (List.mem_append.mp h).elim (a f) (b f)

theorem CheckedForms.excludes {fs : List Form} (h : CheckedForms fs)
    {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypBase inv s c acc) {d : DecodedForm inv} (res : ¬ SimpleErrorForm d.witness) :
    d.form ∉ fs :=
  fun mem => res (h _ mem _ (H.invCanon _ _ d.inInv))

end
end IsaWitness.Std.Cycle.Proof

