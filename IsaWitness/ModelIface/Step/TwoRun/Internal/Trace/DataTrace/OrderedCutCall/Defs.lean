/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.CallLogs

@[expose] public noncomputable section
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.UserView
set_option autoImplicit false

def plainAccsR : AccFnR
  | _, _, .mem m, v => memAccsR m v
  | _, _, _, _ => []

def plainWritesR : WriteFnR
  | _, _, .mem (.write va n _ w), _ => byteWrites va (w.cast (Nat.mul_comm n 8)) n
  | _, _, .mem (.writeP va n _ _ w), _ => byteWrites va (w.cast (Nat.mul_comm n 8)) n
  | _, _, .mem (.writePO va n _ _ _ w), _ => byteWrites va (w.cast (Nat.mul_comm n 8)) n
  | _, _, _, _ => []

end IsaWitness.Std.Leak
