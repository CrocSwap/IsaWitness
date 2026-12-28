/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.SystemOps
public import IsaWitness.ModelIface.Step.Export.S3UserSysCallsTSub
public import IsaWitness.ModelIface.Step.Export.UserWaitEntry
public import IsaWitness.Cycle.Export.S3StageB

@[expose] public section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.InstructionFacts
open IsaWitness.Release.Export.Faults
open IsaWitness.ModelIface.Step.S3TimedWait IsaWitness.ModelIface.Step.S3DcVa

namespace IsaWitness.Release.Export.SvcOnly
set_option autoImplicit false
set_option maxHeartbeats 1500000
local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier

private theorem plainWait {W : Footprint} {x : State} :
    WaitEntryDone W x NonSvcExit := by
  intro u mid t el rec hi kind regs mem tags lvl ht enabled receipt ed _ pa htake
  exact trap12 hi kind regs mem tags lvl ht enabled receipt ed pa htake

private theorem esbHint {W : Footprint} {x u : State} (hi : ExecInvW W x u)
    (cfg : CycleInterruptEntryConfig u.regs)
    (hs : EsbRunR W x u (.userSys (.hint .SystemHintOp_ESB))) :
    RunOK2 (ExecW x) (ExecW x) NonSvcExit
      ((Call.userSys (.hint .SystemHintOp_ESB)).run u) := by
  have leaves := s3V2Leaves_of_remaining
  obtain ⟨a, v, intdis⟩ := leaves.esbFacts_of_runR hi hs rfl
  have ready := hi.1.1.1
  have normal := leaves.hintEsbCall_runOK2 hi cfg a v intdis
  obtain ⟨t, run, _⟩ := IsaWitness.ModelIface.Arch.S3Esb.Facts.esb_hint_run
    ready.1.user ready.1.off ready.2.1 cfg.2.1 cfg.2.2.1 a v intdis
  have eq : (Call.userSys (.hint .SystemHintOp_ESB)).run u = .ok () t := run
  rw [eq] at normal ⊢
  exact normal

theorem systemHints {W : Footprint} {x u : State} (hi : ExecInvW W x u)
    (dis : W.Pairwise Exception.Disj) (cfg : CycleInterruptEntryConfig u.regs)
    (h : SystemHintOp) (hq : ErrorCallQ u (.userSys (.hint h)))
    (hs : EsbRunR W x u (.userSys (.hint h))) :
    RunOK2 (ExecW x) (ExecW x) NonSvcExit ((Call.userSys (.hint h)).run u) := by
  have hEd : EdscrPreserved12 := fun el rec ret off s t hel ctx quiet brbe ht =>
    IsaWitness.ModelIface.Arch.S3El3Traps.Facts.takeException_preserves_edscr el rec ret off s t
      (hel.elim Or.inl (fun h2 => Or.inr (Or.inl h2))) ctx quiet brbe ht
  have waits := IsaWitness.ModelIface.Step.Export.UserWaitEntry.waitSteps hEd dis hi
    (fun _ hv ne => absurd hv.1.1.1.1.user.el0 ne) plainWait trap3
  have sub := IsaWitness.ModelIface.Step.Export.S3UserSysCallsTSub.facts
  have scope : h ≠ .SystemHintOp_WFET ∧ h ≠ .SystemHintOp_WFIT := hq.scope
  by_cases esb : h = .SystemHintOp_ESB
  · subst h; exact esbHint hi cfg hs
  by_cases wfe : h = .SystemHintOp_WFE
  · subst h; exact systemStepOK waits.1
  by_cases wfi : h = .SystemHintOp_WFI
  · subst h; exact systemStepOK waits.2
  exact systemStepOK (sub.hint_simple_step h esb wfe wfi scope.1 scope.2 hi)

end IsaWitness.Release.Export.SvcOnly
