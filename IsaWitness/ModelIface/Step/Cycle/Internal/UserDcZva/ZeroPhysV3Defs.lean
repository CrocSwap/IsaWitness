/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.Observation
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.SveDataEvent

@[expose] public noncomputable section
open Sail
open Sail.ConcurrencyInterfaceV1
open ArmFull
open IsaWitness.Std
namespace IsaWitness.Std.Leak
set_option autoImplicit false

/-- Append-only event prefix relation (local to M7 DcZvaV3). -/
def EventsPrefixZva (s t : State) : Prop :=
  ∃ δ : List Event, t.events.toList = s.events.toList ++ δ

/-- No event in the delta from `s` to `t` is an SVE data event. -/
def NoSveDataZva (s t : State) : Prop :=
  ∀ e ∈ eventDelta s t, sveDataEvent e = false

end IsaWitness.Std.Leak
