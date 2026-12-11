/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.UserView.ReleaseSetupFrameDefs
import all IsaWitness.Std.Base.Schema
import all IsaWitness.Std.Base.Inventory
import all IsaWitness.Std.UserView.UserView.ReleaseSetupFrameDefs

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.UserView

set_option autoImplicit false

/-- Register initialization draws an undefined integer for SEE at site
7641. The corrected instruction boundary explicitly selects `-1`, below
all A64 decode clause indices, independently of that initialization draw. -/
def seeResetValue : Int := -1

/-- Reset only the decoder's retry latch at the instruction boundary. -/
def resetSeeState (s : State) : State :=
  {s with regs := Register.SEE.set seeResetValue s.regs}

/-- The correction changes the incoming latch once. In-cycle SEE retries
and every success, error and reached state come from the original cycle. -/
def correctedTopLevel {real : Type} [SailReal real] : SailM Unit :=
  fun s => (__TopLevel (real := real) () : SailM Unit) (resetSeeState s)

/-- The checked boundary equation for the SEE correction. -/
def SeeResetPerInstruction (real : Type) [SailReal real] (cycle : SailM Unit) : Prop :=
  ∀ s, cycle s = (__TopLevel (real := real) () : SailM Unit) (resetSeeState s)

end IsaWitness.Std.UserView
end
