/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.Observation
public import IsaWitness.ModelIface.Core.Interface.Model

@[expose] public noncomputable section
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

def isExplicitV2 : Access_kind arm_acc_type → Bool
  | .AK_arch (.SAcc_NT_GPR _) | .AK_arch (.SAcc_NT_ASIMD _) => true
  | .AK_explicit _ => true
  | .AK_arch (.SAcc_ASIMD _) => true
  | _ => false

def nonDataReadBytesV2 (es : List Event) : List Nat :=
  es.flatMap fun
    | e@(.memRead _ _ _ k _) => if isExplicitV2 k then [] else readBytes e
    | _ => []

def dataVATraceV2 (es : List Event) : List (Option Nat × Nat × Bool) :=
  es.filterMap fun
    | .memRead _ n va k _ => if isExplicitV2 k then some (va, n, false) else none
    | .memWrite _ n va k _ _ => if isExplicitV2 k then some (va, n, true) else none
    | _ => none

end IsaWitness.Std.Leak
