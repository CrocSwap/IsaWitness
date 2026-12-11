/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReleaseCycleFrames
public import IsaWitness.Chip.GB10.ReleaseCycleSError
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- A checked release row names its form and encoding. Its side conditions apply
only to the selected operands, at the actual decoder entry state. -/
structure ReleaseOutcomeForm where
  form : Form
  fields : Type
  encode : fields → BitVec 32
  side : (real : Type) → [SailReal real] → (State → Prop) → fields → State → Prop
  outcome : ∀ (real : Type) [SailReal real] [SailReal.Laws real] (Extra : State → Prop) (x : fields) (s : State),
    UserReady form s → CycleExecReady s → ThisInstrA64 s.regs → MatchesChipFull gb10 s.regs →
    encode x = Register.«__ThisInstr».get s.regs → side real Extra x s →
    let act := (__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs) : SailM Unit)
    AvoidsSErrorAt act s ∧ CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (act s)

/-- Fetch and userMid supply the word witness consumed by the selected row. -/
def gb10ReleaseOutcomeSelected {real : Type} [SailReal real] (rows : List ReleaseOutcomeForm) (Extra : State → Prop) (s : State) : Prop :=
  ∃ row ∈ rows, ∃ x : row.fields, row.encode x = Register.«__ThisInstr».get s.regs ∧
    UserReady row.form s ∧ MatchesChipFull gb10 s.regs ∧ row.side real Extra x s

theorem gb10_release_selected_outcome {real : Type} [SailReal real] [SailReal.Laws real] {rows : List ReleaseOutcomeForm}
    {Extra : State → Prop} (s : State) (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs)
    (selected : gb10ReleaseOutcomeSelected (real := real) rows Extra s) :
    let act := (__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs) : SailM Unit)
    AvoidsSErrorAt act s ∧ CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (act s) := by
  obtain ⟨row, _, x, word, ready, chip, side⟩ := selected
  exact row.outcome real Extra x s ready phase latch chip word side

/-- The program supplies its own predicate at nonterminal exits from this
particular encoding. The architectural execution and epilogue predicates come
from the checked decoder receipt. -/
def SelectedExtraAt {real : Type} [SailReal real] (Extra : State → Prop) (word : BitVec 32) (s : State) : Prop :=
  let r := (__DecodeExecute (real := real) .__A64 word : SailM Unit) s
  (∀ t, r = .ok () t → Extra t) ∧
    (∀ e t, r = .error e t → e ≠ .User (.Error_ExceptionTaken ()) → Extra t)

theorem selectedExtraAt_combine {real : Type} [SailReal real] {Extra : State → Prop} {word : BitVec 32} {s : State}
    (base : let act := (__DecodeExecute (real := real) .__A64 word : SailM Unit)
      AvoidsSErrorAt act s ∧ CycleOutcomeReady CycleExecReady CycleEpilogueReady (act s))
    (extra : SelectedExtraAt (real := real) Extra word s) :
    let act := (__DecodeExecute (real := real) .__A64 word : SailM Unit)
    AvoidsSErrorAt act s ∧ CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (act s) := by
  dsimp only at base ⊢
  refine ⟨base.1, ?_⟩
  have phase := base.2
  cases h : (__DecodeExecute (real := real) .__A64 word : SailM Unit) s with
  | ok v t => exact ⟨by rwa [h] at phase, extra.1 t h⟩
  | error e t =>
    rw [h] at phase
    cases e with
    | User e =>
      by_cases taken : IsExceptionTaken e
      · simpa only [CycleOutcomeReady, taken, ite_true] using phase
      · simp only [CycleOutcomeReady, taken] at phase ⊢
        exact ⟨phase, extra.2 _ t h (by rintro ⟨⟩; exact taken rfl)⟩
    | _ => exact ⟨phase, extra.2 _ t h (by intro bad; cases bad)⟩

end IsaWitness.Chip.GB10
end
