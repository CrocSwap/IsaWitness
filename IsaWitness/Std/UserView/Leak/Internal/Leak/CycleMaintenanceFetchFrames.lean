/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.Fn.M0246
public import IsaWitness.Std.Kit.Core.SuccessFrame
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.TakeException
import IsaWitness.Std.Kit.Tools.ProjectionFrame

/-! A successful software-step check keeps the fetch mode. -/

public section
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.UserView.Decode (takeException_noOk)
open IsaWitness.Std.Kit.Core.SuccessFrame (NeverReturns)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 40000

private def fetchMode (s : State) : BitVec 1 := s.regs.PSTATE.nRW

theorem fetchTakeException_never (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) :
    NeverReturns (AArch64_TakeException el rec ret off) :=
  takeException_noOk el rec ret off

set_option isawitness.sourceFrame.noReturnFacts "IsaWitness.Std.Leak.fetchTakeException_never" in
source_no_return stepException_never : (AArch64_SoftwareStepException () : SailM Unit)

set_option isawitness.sourceFrame.noReturnFacts "IsaWitness.Std.Leak.stepException_never" in
source_success_projection_frame step_mode : (CheckSoftwareStep () : SailM Unit) using fetchMode

end IsaWitness.Std.Leak
end
