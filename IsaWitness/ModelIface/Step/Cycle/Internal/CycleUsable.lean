/- USABLE (statement package, cycle lane): the producers as hypotheses compose into a one-step
    equation of
__TopLevel with the user instruction body exposed (fetch, decode-execute, epilogue as named pieces).
    -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleStmt
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView
open IsaWitness.Std.UserView.StepInt
open IsaWitness.Std
open ArmFull.Register
noncomputable section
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

/-- Consumer: under Off, one __TopLevel step is the draws, the interrupt decision and, without an
    interrupt, the
RESET check followed by StepInt.userBody, all under the top handler. -/
theorem topLevel_userBody (hS : CycleSplit) (hU : UserStep) (s : State) (hoff : Debug.Off s) :
    __TopLevel () s = (do
      let req ← cycleDraws
      sailTryCatch (do
          let taken ← TakePendingInterrupts req
          if !taken then (do
            let w ← readReg Branchtypetaken
            if BEq.beq w BranchType.BranchType_RESET then (do
              CheckResetCatch ()
              writeReg Branchtypetaken BranchType.BranchType_UNKNOWN)
            else pure ()
            (StepInt.userBody : SailM Unit))
          else pure ())
        topHandler) s := by
  rw [hS real s hoff]
  simp only [StepInt.userBody, ← hU real]

end
end IsaWitness.Std.UserView
