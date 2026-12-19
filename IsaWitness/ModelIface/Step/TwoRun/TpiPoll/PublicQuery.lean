/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.PollPubAgreementDefs
public import IsaWitness.ModelIface.Step.CycleReadsDefs

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.UserView IsaWitness.Std.UserView.CycleReads IsaWitness.Std.UserView.PollPub
namespace IsaWitness.ModelIface.Step.TwoRun.TpiPoll
set_option autoImplicit false

/-- A pub-only register query: equal values from `V`-agreement. -/
def PubQ {α : Type} (p : SailM α) : Prop := RegisterQuery p ∧ ActionRequires pollPubReads p

end IsaWitness.ModelIface.Step.TwoRun.TpiPoll
