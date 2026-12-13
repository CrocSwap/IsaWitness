module
public import ArmFull
public import IsaWitness.Arch.Interface.Exception.Drive

/-! [F] definitions of `IsaWitness.Std.Arch.Exception.Internal.Svc` that ArchFacts statements cite
  (D694). -/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception.Drive
namespace IsaWitness.Std.Exception

/-- `X` at `s` behaves as some `Y` with property `P`, run at a state with the same registers,
memory, tags and
events (only the choice counters may differ). -/
def Lead (X : SailM Unit) (s : State) (P : SailM Unit → Prop) : Prop :=
  ∃ (Y : SailM Unit) (s' : State), P Y ∧ Same s s' ∧ X s = Y s'

end IsaWitness.Std.Exception
