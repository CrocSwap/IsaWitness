/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryCatchRuns
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-!
# `Arch.Debug.Internal.HaltingFrame`: the halting query writes no register

The frame of `HaltingAllowed`, checked against the model source, and its
consequence for the registers. Kept in an internal module so that the frame
vocabulary stays out of the export that states the consequence.
-/

public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std

namespace IsaWitness.Std.Debug
set_option autoImplicit false
set_option maxRecDepth 40000

/-- What the halting query leaves in place. -/
def haltingReadFrame (s : State) := (s.regs, s.mem, s.tags, s.events)
source_success_projection_frame haltingFrame :
  (fun (_ : Unit) => HaltingAllowed ()) using haltingReadFrame

/-- A successful halting query leaves the registers unchanged. -/
theorem haltingAllowed_regs {u t : State} {c : Bool}
    (run : HaltingAllowed () u = .ok c t) : t.regs = u.regs :=
  congrArg Prod.fst (haltingFrame () u c t run)

end IsaWitness.Std.Debug
end
