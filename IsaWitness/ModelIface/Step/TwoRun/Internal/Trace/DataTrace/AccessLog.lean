/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.CallLogs

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
namespace IsaWitness.Std.Leak
set_option autoImplicit false
noncomputable def accLogR (H : Handler) (A : AccFnR) : Prog → State → List (Bool × BitVec 64 × Nat)
  | .done, _ => []
  | .setRegs g _ k, s => accLogR H A k { s with regs := g s s.regs }
  | .bump site k, s => accLogR H A k (bumpState site s)
  | .skip ks k, s => accLogR H A k (skipState (ks s.regs) s)
  | .peek f k, s => accLogR H A (k (f s.regs)) s
  | .choose site u k, s =>
    match u.run (nextLabel site s) (bumpState site s) with
    | .ok v s' => accLogR H A (k v) s'
    | .error _ _ => []
  | .test c t e, s => if c s then accLogR H A t s else accLogR H A e s
  | .call c k, s =>
    match H (c s) s with
      | .ok v s' => A s.regs (c s) v ++ accLogR H A (k v) s'
      | .error _ _ => []
  | .raise _, _ => []
end IsaWitness.Std.Leak
