/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.CallRun
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.S3CallSub.Exc
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.S3Undef
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.S3DcVa.Receipts
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.EntryIesbObserved

@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle
open IsaWitness.ModelIface.Model

set_option autoImplicit false
namespace IsaWitness.Release.Export.SvcOnly
local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier

theorem routed_nonSvc {s : State} (ready : CycleExecReady s) (frame : ExecFrame s.regs)
    {el : BitVec 2} (route : el = 1#2 ∨ el = 2#2 ∧ el2At s.regs = true)
    {m : SailM Unit} {kind : ArmFull.Exception} (hk : EntryReportKind kind)
    (ns : kind ≠ .Exception_SupervisorCall) (ni : kind ≠ .Exception_IRQ)
    (nf : kind ≠ .Exception_FIQ)
    (handoff : Lead m s (fun next => ∃ rec : ExceptionRecord, rec.exceptype = kind ∧
      rec.pavalid = false ∧ next = AArch64_TakeException el rec s.regs._PC 0)) :
    ∃ t, m s = .error (.User (.Error_ExceptionTaken ())) t ∧ NonSvcExit t := by
  have user := ready.1.user
  have he : el = EL1 ∨ el = EL2 ∨ el = EL3 := route.imp_right (fun h => Or.inl h.1)
  have on2 : el = EL2 → (el2Enabled s).1 = true := by
    rw [_root_.IsaWitness.Std.SimdAccess.el2EnabledSites s user.noAArch32Above user.aa64el0]
    rcases route with rfl | ⟨_, h⟩
    · intro h; cases h
    · exact fun _ => h
  obtain ⟨_, _, t, _, _, _, _, run, ht, _, spe, ss⟩ :=
    S3Undef.routed_take_pf s ready frame.1.1 frame.1.2.1 frame.2 el he on2 hk handoff
  refine ⟨t, run, fun _ => ⟨⟨spe, ss⟩, ?_⟩⟩
  obtain ⟨next, entry, ⟨rec, ty, _, rfl⟩, same, lead⟩ := handoff
  have ctx := S3DcVa.Receipts.entryCtx_of_regs user ready.1.off ready.2.1 frame.1.2.1 same.1 el route
  have quiet := S3DcVa.Receipts.catchQuiet_of_off ready.1.off same.1
  have hr := ((IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.EntryIesbObserved.takeException_observed el rec s.regs._PC 0 entry ctx quiet).2
    (.Error_ExceptionTaken ()) t (lead.symm.trans run)).2
  exact esr_ne_svc_of_receipt he (by rw [ty]; exact ns) (by rw [ty]; exact ni) (by rw [ty]; exact nf) ht hr

theorem sp_nonSvcCalls {W : Footprint} {sX : State} :
    NonSvcCalls W [.spAlignmentFault] sX := by
  intro α a s hk hi _
  cases a with
  | exc op =>
    cases op with
    | spAlignmentFault =>
      have ready := hi.1.1.1
      have user := ready.1.user
      have hand := S3CallSub.Exc.spAlign_handoff s user.el0 user.noAArch32Above user.aa64el0
      let el := if el2At s.regs && hcrTge s.regs then EL2 else EL1
      have he : el = 1#2 ∨ el = 2#2 ∧ el2At s.regs = true := by
        unfold el
        split
        · rename_i h; exact .inr ⟨rfl, (Bool.and_eq_true_iff.mp h).1⟩
        · exact .inl rfl
      obtain ⟨t, run, exit⟩ := routed_nonSvc ready hi.1.1.2.1 he (kind := .Exception_SPAlignment)
        (by simp [EntryReportKind]) (by intro h; cases h) (by intro h; cases h)
        (by intro h; cases h) hand
      exact ⟨fun _ => runOK2_of_taken_nonSvc run exit, fun _ => runOK2_of_taken_nonSvc run exit⟩
    | _ => simp [Call.kind, Exc.kind] at hk
  | mem op => cases op <;> simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | _ => simp [Call.kind] at hk

end IsaWitness.Release.Export.SvcOnly
