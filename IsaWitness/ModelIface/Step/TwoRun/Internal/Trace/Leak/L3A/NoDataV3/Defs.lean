/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Pair.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.SveDataEvent

@[expose] public noncomputable section
namespace IsaWitness.ModelIface.Step.Leak.L3A
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Leak
set_option autoImplicit false

/-- `t`'s event log extends `s`'s event log. -/
def EventsPrefix (s t : State) : Prop :=
  ∃ δ : List Event, AppendsEvents s t δ

/-- No SVE data read/write events occur in the delta from `s` to `t`. -/
def NoSveData (s t : State) : Prop :=
  ∀ e ∈ eventDelta s t, sveDataEvent e = false

end IsaWitness.ModelIface.Step.Leak.L3A
