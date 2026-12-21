/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.CycleStmt
public import IsaWitness.ModelIface.Step.Shims

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView
open IsaWitness.Std.UserView.StepInt
open IsaWitness.Std
open ArmFull.Register
variable {real : Type} [SailReal real]

/-- The user body: the instruction step with fetch, decode-execute and epilogue named. -/
def StepInt.userBody : SailM Unit := do
  let drawn ← userPrefix
  sailTryCatch (do
      let pc ← userFetchAddr
      let fetched ← __FetchInstr pc
      userMid fetched.1 fetched.2
      __DecodeExecute fetched.1 fetched.2
      PMUEvent PMU_EVENT_INST_RETIRED)
    (execHandler drawn.1 drawn.2)
  userEnd

end IsaWitness.Std.UserView
