/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeCatalogue
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

/-- A raw decoder row excludes internal model errors under its architectural prerequisites. -/
def BranchDecodeForm.NoModelError {context : State → Prop}
    (row : BranchDecodeForm context) : Prop :=
  ∀ (real : Type) [SailReal real] [SailReal.Laws real] (x : row.fields) (s : State),
    UserReady row.form s → Debug.Off s → ThisInstrA64 s.regs → context s → row.cfg x s →
    NoME (__DecodeExecute (real := real) .__A64 (row.encode x)) s

theorem decodeRows_noME_cons {context : State → Prop} {head : BranchDecodeForm context}
    {tail : List (BranchDecodeForm context)} (clean : head.NoModelError)
    (checked : ∀ row ∈ tail, row.NoModelError) : ∀ row ∈ head :: tail, row.NoModelError := by
  intro row present
  rcases List.mem_cons.mp present with same | other
  · subst row
    exact clean
  · exact checked row other

theorem selectedDecodeNoModelError {real : Type} [SailReal real] [SailReal.Laws real]
    {context : State → Prop} {rows : List (BranchDecodeForm context)}
    (checked : ∀ row ∈ rows, row.NoModelError)
    (s : State) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (selected : branchDecodeSelected rows s) :
    NoME (__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)) s := by
  obtain ⟨row, present, x, word, ready, configured, within⟩ := selected
  rw [← word]
  exact checked row present real x s ready off encoding configured within

end IsaWitness.Std.UserView.Decode
end
