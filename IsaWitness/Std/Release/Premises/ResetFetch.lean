module
public import IsaWitness.Std.UserView.Frame.Internal.SeeScope
import all IsaWitness.Std.UserView.Frame.Internal.SeeScope
public import IsaWitness.Std.UserView.SeeResetPerInstructionDefs
import all IsaWitness.Std.UserView.SeeResetPerInstructionDefs
import all IsaWitness.Std.Arch.Fetch.FetchStmt

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192

public section
namespace IsaWitness.Std.UserView.SeeScope

#prop_gen ArmFull.Functions.CreateAccDescIFetch SeeKeep SeeAuto by write_keep_tac SeeKeep SeeAuto

theorem ifetchAcc_reset (s : State) : ifetchAcc (resetSeeState s) = ifetchAcc s :=
  by
    change ifetchAcc (W Register.SEE seeResetValue s) = _
    simpa only [ifetchAcc] using FetchCongr.runVal_write ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.CreateAccDescIFetch ())) seeResetValue s

end IsaWitness.Std.UserView.SeeScope
end

