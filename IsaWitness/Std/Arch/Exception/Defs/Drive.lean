module
public import ArmFull
public import IsaWitness.Std.Kit.Pilot.PureInterface
public import IsaWitness.Std.Kit.Pilot.Driver
public import IsaWitness.Std.Kit.Pilot.ModelInterfaceGenerator

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.Drive` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Exception.Internal.Drive`). -/

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option maxRecDepth 100000
namespace IsaWitness.Std.Exception.Drive
abbrev State := SequentialState Regs oracleChoiceSource

/-- A run keeps registers, memory, tags and events (it may advance the choice counters). -/
def Keeps {α : Type} (x : SailM α) (s : State) (v : α) : Prop :=
  ∃ t : State, x s = .ok v t ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags ∧ t.events = s.events

/-- Same registers, memory, tags and events. -/
def Same (s t : State) : Prop := t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags ∧ t.events = s.events

end IsaWitness.Std.Exception.Drive
