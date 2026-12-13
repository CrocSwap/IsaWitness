/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.UserView.ReleaseSetupFrameDefs
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
import IsaWitness.ModelIface.Step.UserView.ReleaseSetupFrameDefs
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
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
