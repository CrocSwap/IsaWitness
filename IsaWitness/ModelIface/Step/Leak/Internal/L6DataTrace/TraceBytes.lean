/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.L6DataTrace.CycleExplicitV2

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
namespace IsaWitness.Std.Leak
set_option autoImplicit false
def EventsPrefix (s t : State) : Prop :=
  ∃ δ : List Event, t.events.toList = s.events.toList ++ δ

abbrev VByte := Bool × Option Nat

def traceBytes (tr : List (Option Nat × Nat × Bool)) : List VByte :=
  tr.flatMap fun a => match a.1 with
    | some v => (List.range a.2.1).map fun i => (a.2.2, some ((v + i) % 2 ^ 64))
    | none => [(a.2.2, none)]

def accBytes (accs : List (Bool × BitVec 64 × Nat)) : List VByte :=
  accs.flatMap fun a => (List.range a.2.2).map fun i => (a.1, some (a.2.1 + BitVec.ofNat 64
    i).toNat)

def runBytes (s t : State) : List VByte := traceBytes (dataVATraceV2 (eventDelta s t))

end IsaWitness.Std.Leak
