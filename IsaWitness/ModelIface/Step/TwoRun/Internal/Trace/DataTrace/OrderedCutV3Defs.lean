/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.OrderedCutDefs
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.DataVATraceV3
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.SveDataEvent

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Leak
set_option autoImplicit false

def runBytesV3 (s t : State) : List VByte := traceBytes (dataVATraceV3 (eventDelta s t))

def NoSveData (s t : State) : Prop := ∀ e ∈ eventDelta s t, sveDataEvent e = false

def MemFaultCutV3 (s t : State) (L : List (Bool × BitVec 64 × Nat)) (n : Nat) (Wr : List (BitVec 64
  × BitVec 8)) :
    Prop :=
  MemFaultCut s t L n Wr ∧ ∀ b, b ∈ runBytesV3 s t ↔ b ∈ (accBytes L).take n

def OrderedCutV3 (s : State) (r : EStateM.Result (Sail.Error exception) State Unit)
    (L : List (Bool × BitVec 64 × Nat)) (ws : List (BitVec 64 × BitVec 8)) : Prop :=
  match r with
  | .ok _ t => MemFaultCutV3 s t L (accBytes L).length ws
  | .error e t => e = .User (.Error_ExceptionTaken ()) ∧
      ∃ n wr, MemFaultCutV3 s t L n wr ∧ n < (accBytes L).length ∧ wr <+: ws

end IsaWitness.Std.Leak
