/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.FaultCutDefs

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
namespace IsaWitness.Std.Leak
set_option autoImplicit false
def OrderedCut (s : State) (r : EStateM.Result (Sail.Error exception) State Unit)
    (L : List (Bool × BitVec 64 × Nat)) (ws : List (BitVec 64 × BitVec 8)) : Prop :=
  match r with
  | .ok _ t => MemDoneCut s t L ws
  | .error e t => e = .User (.Error_ExceptionTaken ()) ∧
      ∃ n wr, MemAbortCut s t L n wr ∧ wr <+: ws

end IsaWitness.Std.Leak
