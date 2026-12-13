module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Core.Tools.FootprintFrame

/-! Definitions of `IsaWitness.Std.Arch.Debug.Internal.Off.Base` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Debug.Internal.Off.Base`). -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception.Drive (Same)

namespace IsaWitness.Std.Debug.Off

-- CORE: an `Answers` fact is a 3-field interface contract at every `Same` state.
@[expose] def QR {α : Type} (P : State → Prop) (r : EStateM.Result (Sail.Error ArmFull.exception)
    State α) (v : α) : Prop :=
  ∃ t, r = .ok v t ∧ P t

/-- The leaf predicate of `Quiet` at `s`, without `choiceState` (taken for the whole run from
`CsKeep`: a leaf state
reached through draws carries its oracle state inside branch-dependent `if`s). -/
@[expose] def QuietAt (s t : State) : Prop :=
  t.mem = s.mem ∧ t.tags = s.tags ∧ t.events = s.events ∧ Footprint.restore CycleAmbient s.regs
      t.regs = s.regs

/-- `r` succeeds with some value and final state satisfying `K`: the intermediate result of a
`resume`
(sequencing through an opaque or compositional step), whose value is not fixed in advance. -/
@[expose] def QRE {β : Type} (K : β → State → Prop) (r : EStateM.Result (Sail.Error
    ArmFull.exception) State β) : Prop :=
  ∃ b t, r = .ok b t ∧ K b t

end IsaWitness.Std.Debug.Off
