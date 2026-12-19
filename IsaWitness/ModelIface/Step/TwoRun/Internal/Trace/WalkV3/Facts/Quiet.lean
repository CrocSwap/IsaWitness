/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.WalkV3.Facts.Shape
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TraceBytes

@[expose] public noncomputable section
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

def WalkQuietV3 {α : Type} (m : SailM α) : Prop :=
  ∀ s a t, m s = .ok a t →
    EventsPrefix s t ∧ ∀ e ∈ eventDelta s t, WalkEventShape e

def ScopedWalkQuietV3 {α : Type} (scope : State → Prop) (m : SailM α) : Prop :=
  ∀ s res u, scope s → m s = .ok res u →
    EventsPrefix s u ∧ ∀ e ∈ eventDelta s u, WalkEventShape e

def ScopedWalkQuietV3E {ε α : Type} (scope : State → Prop) (m : SailME ε α) : Prop :=
  ScopedWalkQuietV3 scope (ExceptT.run m) ∧
  (∀ {s t : State} {r : Except (Sail.Error exception ⊕ ε) α}, scope s → ExceptT.run m s = .ok r t
      → scope t)

end IsaWitness.Std.Leak
