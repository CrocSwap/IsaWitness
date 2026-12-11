/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SystemNoMEFrame
import all IsaWitness.Chip.GB10.SystemNoMEFrame
import all IsaWitness.Chip.GB10.SystemTrapPhaseFrame
import all IsaWitness.Chip.GB10.SysDcZvaOutcome
import all IsaWitness.Std.Model.Closure.Core
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemPhaseFrame
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Arch.Exception.Internal.EntrySveQueries
import all IsaWitness.Std.Kit.Memory.Internal.AccDescEL0
import all IsaWitness.Std.Arch.Translate.Internal.L2.TopFrame
import all IsaWitness.Std.Arch.Exception.Internal.IntHookEl0

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.Exception IsaWitness.Std.Mem
open IsaWitness.Std.Translate.Proof

namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1100000

private theorem executionHost (s : State) (phase : CycleExecReady s) (shape : VheWitnessShape s) :
    (el2Enabled s).1 = true := by
  have host := vheHostAt shape
  simp only [hostAt, Bool.and_eq_true] at host
  exact (el2Enabled_at_user s ((cycleExecReady_iff s).1 phase).1.user).trans host.1.2

private theorem asidRun (s : State) (phase : CycleExecReady s) (shape : VheWitnessShape s) :
    ∃ v t, ASID_read () s = .ok v t ∧ t.regs = s.regs := by
  have enabled := executionHost s phase shape
  let t := (el2Enabled s).2
  let u := (elUsing EL2 t).2
  have ht : t.regs = s.regs := el2Enabled_regs s
  have hu : u.regs = s.regs := (elUsing_regs EL2 t).trans ht
  have user := ((cycleExecReady_iff s).1 phase).1.user
  have query : EL2Enabled () s = .ok true t := by
    rw [el2Enabled_run, enabled]
  have mode : ELUsingAArch32 EL2 t = .ok false u :=
    elUsingAbove_run EL2 t (ht.symm ▸ user.noAArch32Above) (by decide)
  have hcr : (Register.HCR_EL2.get u.regs) = vheHcr := hu.symm ▸ shape.hcr
  have both : ((_get_HCR_EL2_Type_E2H vheHcr +++ _get_HCR_EL2_Type_TGE vheHcr) == 0b11#2) = true := rfl
  unfold ASID_read
  simp only [bind, EStateM.bind, query, mode, pure, EStateM.pure, Bool.not_false, ↓reduceIte,
    PreSail.readReg_apply, hcr, both]
  split <;> exact ⟨_, u, rfl, hu⟩

private theorem cssFrame (s : State) (phase : CycleExecReady s) :
    RegsFrameOk (CurrentSecurityState ()) s := by
  intro t same
  have live := (cycleExecReady_iff t).1 (Decode.cycleExecReady_sameRegs same phase)
  have user := live.1.user
  have ran := securityStateAtEL_run' _ user.el0 t user.noAArch32Above user.securityEncoding
  have read : (readReg Register.PSTATE : SailM ProcState) t = .ok t.regs.PSTATE t := rfl
  refine ⟨_, _, (bind_okS read).trans ran, IntHookEl0.skip_frame _ _⟩

private theorem targetSecurityRun (base : State) (phase : CycleExecReady base) (ns nse : BitVec 1) :
    FramedNoME base (TargetSecurityState ns nse) := by
  intro s same
  have live := (cycleExecReady_iff s).1 (Decode.cycleExecReady_sameRegs same phase)
  obtain ⟨noRme, el3, secure⟩ := live.2
  have u := live.1.user
  have ns0 : security0 s.regs = .SS_NonSecure := by
    simp [security0, noRme, el3]
    exact secure
  have state := securityStateAtEL_run' _ u.el0 s u.noAArch32Above u.securityEncoding
  have ran : TargetSecurityState ns nse s = .ok .SS_NonSecure (skipState (security0Sites s.regs) s) := by
    unfold TargetSecurityState
    rw [bind_okS (show (readReg Register.PSTATE : SailM ProcState) s = .ok s.regs.PSTATE s from rfl)]
    rw [bind_okS (ns0 ▸ state)]
    rfl
  refine ⟨noME_of_ok ran, ?_⟩
  intro x t actual
  rw [ran] at actual
  obtain ⟨rfl, rfl⟩ := EStateM.Result.ok.inj actual
  exact skipState_regs _ _

theorem asidNoME (base : State) (phase : CycleExecReady base) (shape : VheWitnessShape base) :
    FramedNoME base (ASID_read ()) := by
  intro s same
  obtain ⟨value, t, ran, regs⟩ := asidRun s (Decode.cycleExecReady_sameRegs same phase) (vheShapeOfRegs same shape)
  refine ⟨noME_of_ok ran, ?_⟩
  intro v u result
  rw [ran] at result
  obtain ⟨rfl, rfl⟩ := EStateM.Result.ok.inj result
  exact regs

theorem vmidNoME (base : State) (phase : CycleExecReady base) : FramedNoME base (VMID_read ()) := by
  intro s same
  obtain ⟨value, t, ran, frame⟩ := vmid_ok base (cssFrame base phase) s same
  refine ⟨noME_of_ok ran, ?_⟩
  intro v u result
  rw [ran] at result
  obtain ⟨rfl, rfl⟩ := EStateM.Result.ok.inj result
  exact frame.1

theorem hostNoME (base : State) : FramedNoME base (IsInHost ()) := by
  refine FramedNoME.query base _ (fun s => ?_)
  obtain ⟨b, t, got, regs⟩ := hostQuery_ok s.regs.PSTATE.EL s
  refine ⟨b, t, ?_, regs⟩
  unfold IsInHost
  exact (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := s) rfl).trans got

theorem restrictPredictionNoME (base : State) (phase : CycleExecReady base) (shape : VheWitnessShape base)
    (value : BitVec 64) (restriction : RestrictType) :
    FramedNoME base (AArch64_RestrictPrediction value restriction) := by
  unfold AArch64_RestrictPrediction
  repeat' first
    | ev_beta
    | ev_jp
    | ev_hyp
    | (ev_head Bind.bind; refine FramedNoME.bind base _ _ ?_ (fun _ => ?_))
    | (ev_head ite; apply FramedNoME.branch)
    | (ev_head Pure.pure; exact FramedNoME.query base _ (fun _ => ⟨_, _, rfl, rfl⟩))
    | (ev_head ArmFull.readReg; exact FramedNoME.query base _ (fun _ => ⟨_, _, rfl, rfl⟩))
    | (ev_head occLabel; exact FramedNoME.query base _ (fun s => ⟨_, _, occLabel_run _ s, rfl⟩))
    | (ev_head undefined_ExecutionCntxt; exact FramedNoME.query base _ (fun _ => ⟨_, _, rfl, rfl⟩))
    | (ev_head ASID_read; exact asidNoME base phase shape)
    | (ev_head VMID_read; exact vmidNoME base phase)
    | (ev_head IsInHost; exact hostNoME base)
    | (ev_head ELIsInHost; exact FramedNoME.query base _ (fun s => hostQuery_ok _ s))
    | (ev_head EL2Enabled; exact FramedNoME.query base _ fun s => ⟨_, _, el2Enabled_run s, el2Enabled_regs s⟩)
    | (ev_head HaveEL; exact FramedNoME.query base _ fun s => ⟨_, _, Exception.haveEL_run _ s, rfl⟩)
    | (ev_head HaveRME; exact FramedNoME.query base _ fun s =>
        ⟨_, _, isFeatureImplemented_run .FEAT_RME s, rfl⟩)
    | (ev_head TargetSecurityState; exact targetSecurityRun base phase _ _)
    | (ev_head EndOfInstruction; exact FramedNoME.userError fun s _ => ⟨_, s, rfl⟩)

end IsaWitness.Chip.GB10
end
