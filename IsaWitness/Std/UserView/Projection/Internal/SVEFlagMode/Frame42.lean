/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Projection.Internal.SVEFlagMode.Source42
public import IsaWitness.Std.UserView.Projection.Internal.SVEFlagMode.Core
import all IsaWitness.Std.UserView.Projection.Internal.SVEFlagMode.Source42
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
source_success_projection_frame SVEFlags_PTRUES_P_S___frame :
  fun (VL : Nat) (d : Nat) (esize : Nat) (pat : (BitVec 5)) (setflags : Bool) => SVEFlags_PTRUES_P_S__ VL d esize pat setflags using decoderCutMode

theorem execute_PTRUES_P_S___decoderCutMode (VL : Nat) (d : Nat) (esize : Nat) (pat : (BitVec 5)) (setflags : Bool) :
    Preserves decoderCutMode (execute_PTRUES_P_S__ VL d esize pat setflags) := by
  have framed := SVEFlags_PTRUES_P_S___frame VL d esize pat setflags
  simpa (config := {decide := true}) only
    [SVEFlags_PTRUES_P_S__, execute_PTRUES_P_S__, writeNZCV, pstateWrite, bind_assoc, pure_bind, Bool.false_eq_true, ite_true, ite_false, reduceCtorEq] using framed

end IsaWitness.Std.UserView.SVEFlagMode
end
