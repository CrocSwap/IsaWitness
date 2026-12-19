/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.DataVATraceV3

@[expose] public noncomputable section
open Sail
open Sail.ConcurrencyInterfaceV1
open ArmFull
open IsaWitness.Std
namespace IsaWitness.Std.Leak.FetchND.V3
set_option autoImplicit false

def EvOK (s t : State) : Prop := ∃ δ, t.events.toList = s.events.toList ++ δ ∧ dataVATraceV3 δ = []

end IsaWitness.Std.Leak.FetchND.V3
