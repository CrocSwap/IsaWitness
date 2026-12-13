module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Defs.Draws

/-! Definitions of `IsaWitness.Std.Arch.Translate.Internal.Run` (charter H6: definition-only module;
  the proofs stay in `IsaWitness.Std.Arch.Translate.Internal.Run`). -/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate



/-- A query that reads only registers: from any state with `s`'s registers it returns `v` and
  changes nothing. -/
def RegsVal {α : Type} (m : SailM α) (s : State) (v : α) : Prop := ∀ t : State, t.regs = s.regs → m
    t = .ok v t






end IsaWitness.Std.Translate.Proof
