/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Projection.Internal.SVEFlagMode.Source57
public import IsaWitness.Std.UserView.Projection.Internal.SVEFlagMode.Core
import all IsaWitness.Std.UserView.Projection.Internal.SVEFlagMode.Source57
import all IsaWitness.Std.UserView.Projection.Internal.SVEFlagMode.Core
public section
namespace IsaWitness.Std.UserView.SVEFlagMode
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Core.SuccessFrame
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3700000
set_option Elab.async false

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.UserView.SVEFlagMode.writeNZCV_decoderCutMode,IsaWitness.Std.UserView.SVEFlagMode.occLabel_decoderCutMode,IsaWitness.Std.UserView.SVEFlagMode.abort_decoderCutMode,IsaWitness.Std.UserView.SVEFlagMode.takeException_decoderCutMode" in
source_success_projection_frame SVEFlags_PFIRST_P_P_P___frame :
  fun (VL : Nat) (dn : Nat) (esize : Nat) (g : Nat) => SVEFlags_PFIRST_P_P_P__ VL dn esize g using decoderCutMode

theorem execute_PFIRST_P_P_P___decoderCutMode (VL : Nat) (dn : Nat) (esize : Nat) (g : Nat) :
    Preserves decoderCutMode (execute_PFIRST_P_P_P__ VL dn esize g) := by
  have framed := SVEFlags_PFIRST_P_P_P___frame VL dn esize g
  simpa (config := {decide := true}) only
    [SVEFlags_PFIRST_P_P_P__, execute_PFIRST_P_P_P__, writeNZCV, pstateWrite, bind_assoc, pure_bind, Bool.false_eq_true, ite_true, ite_false, reduceCtorEq] using framed

end IsaWitness.Std.UserView.SVEFlagMode
end
