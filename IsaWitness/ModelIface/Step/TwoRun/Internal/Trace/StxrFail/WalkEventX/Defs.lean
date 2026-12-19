/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.WalkEventV3

@[expose] public noncomputable section
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

/-- An SME, DCZero or GCS valued write: explicit for the memory-model bridge (`armCls`) but not
for `isExplicitV3`. -/
def archExtraWrite : Event → Bool
  | .memWrite _ _ _ (.AK_arch (.SAcc_SME _)) (some _) _ => true
  | .memWrite _ _ _ (.AK_arch (.SAcc_DCZero _)) (some _) _ => true
  | .memWrite _ _ _ (.AK_arch (.SAcc_GCS _)) (some _) _ => true
  | _ => false

/-- `WalkEventV3` strengthened with "not an SME/DCZero/GCS write". -/
def WalkEventX (e : Event) : Prop := WalkEventV3 e ∧ archExtraWrite e = false

end IsaWitness.Std.Leak
