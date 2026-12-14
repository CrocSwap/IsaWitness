/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Pair
import IsaWitness.ModelIface.Step.Projection.Internal.ScopedCallGraph
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Devices
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Oracle
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.LeafAttributes
public import IsaWitness.ModelIface.Step.Projection.Internal.ScopedCallGraph
public import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.TakeException
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section






















/-! Successful wait pairs and non-returning trap boundaries for HINT. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000

private theorem checkedWriteWfeSleep (v : Bool) : Checked (ArmFull.writeReg Register.IsWFEsleep v)
  := by
  apply checkedRegWrite
  intro a b h
  exact congrArg (Register.IsWFEsleep.set v) h

private theorem checkedWriteWfiSleep (v : Bool) : Checked (ArmFull.writeReg Register.IsWFIsleep v)
  := by
  apply checkedRegWrite
  intro a b h
  exact congrArg (Register.IsWFIsleep.set v) h

private theorem checkedWriteDormant (v : BitVec 32) : Checked (ArmFull.writeReg
  Register._DormantCtlReg v) := by
  apply checkedRegWrite
  intro a b h
  exact congrArg (Register._DormantCtlReg.set v) h


private theorem checkedNever {α : Type} {m : SailM α}
    (never : ∀ s a t, m s ≠ .ok a t) : Checked m := by
  constructor
  · intro _ _ _ actual
    exact (never _ _ _ actual).elim
  · intro _ _ _ _ _ _ _ _ _ actual
    exact (never _ _ _ actual).elim

open IsaWitness.Std.UserView.Decode in
private theorem wfxTrap_noOk (typ : WFxType) (el : BitVec 2) :
    NoOk (AArch64_WFxTrap typ el) := by
  unfold AArch64_WFxTrap
  repeat' first
  | ev_beta
  | ev_jp
  | (ev_head Bind.bind; refine noOk_bind_right (fun _ => ?_))
  | (ev_head ite; refine noOk_ite (fun _ => ?_) (fun _ => ?_))
  | (ev_head AArch64_TakeException; exact takeException_noOk _ _ _ _)

open IsaWitness.Std.UserView.Decode in
private theorem failTransaction_noOk (cause : TMFailure) (retry : Bool) :
    NoOk (FailTransaction cause retry) := by
  unfold FailTransaction FailTransaction__1
  repeat' first
  | ev_beta
  | ev_jp
  | (ev_head Bind.bind; refine noOk_bind_right (fun _ => ?_))
  | (ev_head EndOfInstruction; exact noOk_endOfInstruction)
  | ev_hyp
  | (ev_head ite; refine noOk_ite (fun _ => ?_) (fun _ => ?_))

public theorem C6WalkQueryLeaf.ArmFull.Functions.AArch64_WFxTrap (typ : WFxType) (el : BitVec 2) :
    Checked (_root_.ArmFull.Functions.AArch64_WFxTrap typ el) :=
  checkedNever (wfxTrap_noOk typ el)

public theorem C6WalkQueryLeaf.ArmFull.Functions.FailTransaction (cause : TMFailure) (retry : Bool)
  :
    Checked (_root_.ArmFull.Functions.FailTransaction cause retry) :=
  checkedNever (failTransaction_noOk cause retry)

public theorem C6WalkQueryLeaf.ArmFull.Functions.EndOfInstruction (u : Unit) :
    Checked (_root_.ArmFull.Functions.EndOfInstruction u) := by
  cases u
  exact checkedNever IsaWitness.Std.UserView.Decode.noOk_endOfInstruction

private theorem checkedWriteEvent (value : BitVec 1) :
    Checked (ArmFull.writeReg Register.EventRegister value) :=
  checkedRegWrite _ _ (fun h => congrArg (Register.EventRegister.set value) h)



macro "wait_step" : tactic => `(tactic| repeat'
  first
  | (ev_head ArmFull.readReg; first
      | exact checkedRegRead Register.EventRegister (fun h =>
          (congrArg Register.EventRegister.get h).symm)
      | exact checkedRegRead Register._DormantCtlReg (fun h =>
          (congrArg Register._DormantCtlReg.get h).symm)
      | exact checkedRegRead Register._HCR (fun h =>
          (congrArg Register._HCR.get h).symm)
      | exact checkedRegRead Register.__GIC_Pending (fun h =>
          (congrArg Register.__GIC_Pending.get h).symm)
      | exact checkedRegRead Register.TSTATE (fun h =>
          (congrArg Register.TSTATE.get h).symm))
  | (ev_head ArmFull.writeReg; first
      | exact checkedWriteEvent _
      | exact checkedWriteWfeSleep _
      | exact checkedWriteWfiSleep _
      | exact checkedWriteDormant _)
  | walk_query_step)


#scoped_call_slice ArmFull.Functions.WaitForEvent
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [] take 4 by wait_step
#scoped_call_slice ArmFull.Functions.WaitForInterrupt
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [] take 1 by wait_step
end


public section
#scoped_call_slice ArmFull.Functions.Hint_WFE
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits,
    ArmFull.Functions.undefined_SCTLRType]
  take 10 callees_only by wait_step

open ArmFull ArmFull.Functions
theorem C6WalkQueryLeaf.ArmFull.Functions.Hint_WFE (timeout : Int) (typ : WFxType) :
    Checked (_root_.ArmFull.Functions.Hint_WFE timeout typ) := by
  unfold _root_.ArmFull.Functions.Hint_WFE
  wait_step
#scoped_call_slice ArmFull.Functions.Hint_WFI
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 9 by wait_step
end


open ArmFull ArmFull.Functions IsaWitness.Std.Kit.Core.SuccessFrame
@[expose] public def waitFrameView (s : IsaWitness.Std.State) : IsaWitness.Std.State :=
  { s with regs := default, choiceOcc := default, choiceState := (default :
    IsaWitness.Std.State).choiceState }

public theorem hintEndInstruction_never (u : Unit) : NeverReturns (EndOfInstruction u) := by
  cases u
  exact IsaWitness.Std.UserView.Decode.noOk_endOfInstruction

public theorem hintWfxTrap_never (typ : WFxType) (el : BitVec 2) : NeverReturns (AArch64_WFxTrap
  typ el) :=
  wfxTrap_noOk typ el

public theorem hintFailTransaction_never (cause : TMFailure) (retry : Bool) : NeverReturns
  (FailTransaction cause retry) :=
  failTransaction_noOk cause retry
