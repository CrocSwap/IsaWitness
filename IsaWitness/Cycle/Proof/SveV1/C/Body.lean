/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.SveV1.C
public import IsaWitness.Cycle.Proof.S3V2.TopLevelEq

public section
namespace IsaWitness.Std.SveV1
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
set_option autoImplicit false

variable {real : Type} [SailReal real] {s f x t : State}
  {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}

/-- The catch retains the original draw while decode uses the fetched A64 word. -/
theorem reachBody (reach : ReachExec s f x drawn w) :
    ∃ req s0 s1 s2, cycleDraws s = .ok req s0 ∧
      TakePendingInterrupts req s0 = .ok false s1 ∧ resetCheck s1 = .ok () s2 ∧
      (userBody (real := real) : SailM Unit) s2 =
        (do
          sailTryCatch (do
            __DecodeExecute (real := real) .__A64 w
            retireEvent) (execHandler drawn.1 drawn.2)
          userEnd : SailM Unit) x := by
  obtain ⟨m, ⟨req, s0, s1, s2, _, draw, poll, reset, pre, addr⟩, fetch, mid⟩ := reach
  refine ⟨req, s0, s1, s2, draw, poll, reset, ?_⟩
  simp only [userBody, retireEvent, bind, EStateM.bind, pre, sailTryCatch,
    PreSail.sailTryCatch, EStateM.tryCatch, addr, fetch, mid]

variable [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]

theorem reachTopEq (reach : ReachExec s f x drawn w) (off : Debug.Off s) :
    (__TopLevel (real := real) () : SailM Unit) s =
      sailTryCatch (do
        sailTryCatch (do
          __DecodeExecute (real := real) .__A64 w
          retireEvent) (execHandler drawn.1 drawn.2)
        userEnd : SailM Unit) topHandler x := by
  obtain ⟨_, _, _, _, draw, poll, reset, body⟩ := reachBody (real := real) reach
  have split := S3V2Surge.topLevel_eq
  unfold S3V2F.topLevel_eq at split
  rw [split real s off]
  simp only [bind, EStateM.bind, draw, interruptCatch, sailTryCatch, PreSail.sailTryCatch,
    EStateM.tryCatch, poll, Bool.not_false, ite_true, reset, body]

theorem topOfOutcome (reach : ReachExec s f x drawn w) (off : Debug.Off s)
    (result : RetireOrTaken (__DecodeExecute (real := real) .__A64 w) drawn x t) :
    (__TopLevel (real := real) () : SailM Unit) s = .ok () t := by
  rw [reachTopEq reach off]
  rcases result with ⟨u, v, ok, event, done⟩ | ⟨ex, u, err, branch⟩
  · simp only [bind, EStateM.bind, sailTryCatch, PreSail.sailTryCatch, EStateM.tryCatch,
      ok, event, done]
  · have restore : EStateM.Backtrackable.restore u (EStateM.Backtrackable.save x) = u := rfl
    rcases branch with ⟨taken, done⟩ | ⟨_, handler⟩
    · have eq : ex = .Error_ExceptionTaken () := by
        cases ex <;> first | rfl | contradiction
      subst ex
      simp only [bind, EStateM.bind, sailTryCatch, PreSail.sailTryCatch, EStateM.tryCatch,
        err, restore, execHandler_taken, done]
    · simp only [bind, EStateM.bind, sailTryCatch, PreSail.sailTryCatch, EStateM.tryCatch,
        err, restore, handler]
      rfl

end IsaWitness.Std.SveV1
