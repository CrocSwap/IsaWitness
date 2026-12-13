/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public section
noncomputable section

/-! Signed text (vocabulary.lean.txt, section IsaWitness.Std.Arch.Exception.Defs.Drive); body
  verbatim (D593). Re-rooted per NAMEMAP (D591/D592). -/

namespace IsaWitness.Std.Exception.Drive
open IsaWitness.ModelIface.Model

abbrev State := SequentialState Regs oracleChoiceSource

/-- A run keeps registers, memory, tags and events (it may advance the choice counters). -/
def Keeps {α : Type} (x : SailM α) (s : State) (v : α) : Prop :=
  ∃ t : State, x s = .ok v t ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags ∧ t.events =
      s.events

/-- Same registers, memory, tags and events. -/
def Same (s t : State) : Prop := t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags ∧ t.events =
    s.events


end IsaWitness.Std.Exception.Drive
