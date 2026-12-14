/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Proof.SveV1.M.Ends
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleBttCuts
public import IsaWitness.ModelIface.Step.Cycle.Internal.CyclePending
public import IsaWitness.ModelIface.Step.Cycle.Internal.L3A.MidNoDataV3
public import IsaWitness.ModelIface.Arch.Interface.S3Fetch
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Run
public import IsaWitness.ModelIface.Step.Interface.S3ExecChain

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.SveV1
open UserView Cycle Exception IsaWitness.ModelIface.Arch.S3Fetch
set_option autoImplicit false

theorem FetchHyp.exec {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : FetchHyp s c acc) : CycleExecReady s :=
  ⟨⟨H.ready.cfg.debugOff, ⟨H.ready.el0, H.ready.aarch64, H.ready.noAArch32Above,
      H.ready.securityEncoding, H.ready.aa64el0, H.ready.census.pmuCounters⟩,
      H.ready.cfg.cycleReady, H.hnoReset⟩, H.nonSecure⟩

variable [sf : IsaWitness.ModelIface.Step.StepFacts]
  [fa : IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [ar : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Run.Facts]

private theorem prefixState {s t : State} {v : __InstrEnc × BitVec 32}
    (hz : EdesrZero s.regs) (result : userPrefix s = .ok v t) : t = setReg pipeReg () s := by
  change StepInt.userPrefix s = .ok v t at result
  rw [userPrefix_eq_core s hz, userPrefixCore_before_debug] at result
  simp only [userPrefixA, bind, EStateM.bind, undefined___InstrEnc, internal_pick_at,
    PreSail.internal_pick_at, PreSail.chooseAt, PreSail.undefined_bitvector_at,
    get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, ar.edscr_read_run,
    fa.pipeWrite_run, PreSail.readReg_apply, EStateM.Result.ok.injEq] at result
  exact result.2.symm

theorem prefixFrame {s s4 : State} {drawn : __InstrEnc × BitVec 32}
    (entry : StepReady s) (reach : ReachFetch s s4 drawn) :
    Drive.Same (setReg Register.ShouldAdvanceSS true
      (setReg Register.ShouldAdvanceIT false (setReg pipeReg () s))) s4 := by
  obtain ⟨req, s0, s1, s2, s3, draw, pend, reset, pref, addr⟩ := reach
  have init := cycleDraws_state draw
  subst s0
  have same := takePending_false_same entry.user.aarch64 pend
  have step := takePending_false_stepReady entry pend
  have noReset : resetCheck s1 = .ok () s1 := by
    have b := step.btt
    unfold BttNotReset at b
    have hb : (s1.regs.Branchtypetaken == BranchType.BranchType_RESET) = false := by
      cases hx : s1.regs.Branchtypetaken <;> first | exact absurd hx b | rfl
    simp [resetCheck, bind, EStateM.bind, PreSail.readReg_apply, readReg, hb, pure, EStateM.pure]
  rw [noReset] at reset
  cases reset
  have hp := prefixState step.cycle.edesrZero pref
  subst s3
  have ha := userFetchAddr_run (setReg pipeReg () s1) step.user.aarch64
  have pc : (setReg pipeReg () s1).regs._PC = s.regs._PC := by
    change s1.regs._PC = s.regs._PC
    rw [same.1]
  rw [pc] at ha
  have eq := (EStateM.Result.ok.inj (addr.symm.trans ha)).2
  rw [eq]
  refine ⟨?_, same.2⟩
  exact congrArg (fun r : Regs => Register.ShouldAdvanceSS.set true
    (Register.ShouldAdvanceIT.set false (pipeReg.set () r))) same.1

end IsaWitness.Std.SveV1
