/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.ModelIface.Step.Interface.UserSvc
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.CyclePending
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleFrameBase
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleBtt

import IsaWitness.ModelIface.Step.Cycle.Internal.CycleBttCuts
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleNoME

public noncomputable section



open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std.Cycle (resetCheck)
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception.SvcDecode

namespace IsaWitness.ModelIface.Step.Cycle.Internal.UserObserved
set_option autoImplicit false

private theorem cycleDraws_pending_classes :
    (cycleDraws : SailM InterruptReq) = (do
      let _ ← undefined_bool_at (.site 7639) ()
      let _ ← Halted ()
      let request ← undefined_InterruptReq (.site 7640) ()
      pure (allPendingClasses request)) := rfl

private theorem ite_bind_sail {α β : Type} (c : Bool) (t e : SailM α) (k : α → SailM β) :
    ((if c then t else e) >>= k) = (if c then t >>= k else e >>= k) := by
  cases c <;> rfl

private theorem svcFetchRun_eq :
    svcFetchRun = (do
      let _ ← userPrefixA
      let status ← readReg Register.EDESR
      if !IsZero status then pure none
      else
        let pc ← userFetchAddr
        let fetched ← __FetchInstr pc
        pure (some fetched)) := by
  simp only [svcFetchRun, userPrefixA, userFetchAddr, bind_assoc, pure_bind, ite_bind_sail]


variable [IsaWitness.ModelIface.Step.StepFacts]

private theorem observedFetch {s f x : State} {d : __InstrEnc × BitVec 32} {w : BitVec 32}
    {pc : BitVec 64} (hz : EdesrZero s.regs) (pre : StepInt.userPrefix s = .ok d f)
    (addr : userFetchAddr f = .ok pc x) {t : State}
    (actual : __FetchInstr pc x = .ok (.__A64, w) t) :
    svcFetchRun s = .ok (some (.__A64, w)) t := by
  rw [userPrefix_eq_core s hz, userPrefixCore_before_debug] at pre
  have frame := userPrefixA_edesr s
  cases hp : userPrefixA s with
  | error e q => simp [bind, EStateM.bind, hp] at pre
  | ok picked q =>
    simp only [hp, IsaWitness.Std.Kit.Core.ObservationFrame.stateOf, edesrP] at frame
    have status : q.regs.bank_BitVec_32 Bank_BitVec_32.EDESR = 0#32 := frame.trans hz
    simp only [bind, EStateM.bind, hp, PreSail.readReg_apply, pure, EStateM.pure,
      EStateM.Result.ok.injEq] at pre
    obtain ⟨rfl, rfl⟩ := pre
    rw [svcFetchRun_eq]
    simp [bind, EStateM.bind, hp, PreSail.readReg_apply, readReg, status, IsZero, pure,
      EStateM.pure, addr, actual]

omit [IsaWitness.ModelIface.Step.StepFacts] in
private theorem resetCheck_notReset (s : State) (h : BttNotReset s.regs) :
    resetCheck s = .ok () s := by
  unfold BttNotReset at h
  have hb : (s.regs.Branchtypetaken == BranchType.BranchType_RESET) = false := by
    cases hx : s.regs.Branchtypetaken <;> first | exact absurd hx h | rfl
  simp [resetCheck, bind, EStateM.bind, PreSail.readReg_apply, readReg, hb, pure, EStateM.pure]

theorem word_of_reach {s f x : State} {d : __InstrEnc × BitVec 32} {w : BitVec 32}
    (a64 : s.regs.PSTATE.nRW = 0#1) (btt : BttNotReset s.regs)
    (off : Debug.Off s) (hz : EdesrZero s.regs)
    (reach : IsaWitness.Std.Cycle.ReachExec s f x d w) : cycleA64Word s = some w := by
  obtain ⟨s4, ⟨req, s0, s1, s2, s3, draw, pend, reset, pref, addr⟩, fetch, _⟩ := reach
  have hs0 := cycleDraws_state draw
  subst s0
  have regs := (takePending_false_same a64 pend).1
  rw [resetCheck_notReset s1 (regs.symm ▸ btt)] at reset
  cases reset
  have fetchRun := observedFetch (regs.symm ▸ hz) pref addr fetch
  rw [cycleDraws_pending_classes] at draw
  obtain ⟨discarded, afterChoice, choice, remainder⟩ := UserView.bind_ok draw
  have same := undefined_bool_at_regs choice
  have running : Halted () afterChoice = .ok false afterChoice := by
    rw [Exception.halted_run, same,
      show Exception.haltedB s.regs = false from haltedAt_of_off off]
  have tail : (do
    let request ← undefined_InterruptReq (.site 7640) ()
    pure (allPendingClasses request) : SailM InterruptReq) afterChoice =
      .ok req s := by
    simpa only [bind, EStateM.bind, running] using remainder
  obtain ⟨original, source, actual, ret⟩ := UserView.bind_ok tail
  have returned : EStateM.Result.ok (allPendingClasses original) source = .ok req s := ret
  obtain ⟨rfl, rfl⟩ := EStateM.Result.ok.inj returned
  simp only [cycleA64Word, choice, running, actual, pend, fetchRun]

end IsaWitness.ModelIface.Step.Cycle.Internal.UserObserved
