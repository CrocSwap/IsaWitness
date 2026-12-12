/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTopComplete
import all IsaWitness.Std.Cycle.Proof.S3UndefinedV2
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
public import IsaWitness.Std.UserView.Entry.Internal.SynchronousEntry
import all IsaWitness.Std.Arch.Exception.Internal.EntryLiveness
public import IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import IsaWitness.Std.Arch.Exception.Internal.EntryIesbObserved
import all IsaWitness.Std.UserView.Entry.Internal.SynchronousEntry
import IsaWitness.Std.Arch.Exception.Internal.EntryInterruptRoutes
import IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
public import IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import all IsaWitness.Std.Cycle.Proof.S3Undefined

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false

open IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive IsaWitness.Std.Regime
theorem gb10_sve_undefined_trace {real : Type} [SailReal real]
    {s sF sX : IsaWitness.Std.State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn w)
    (mem : Mem.Store.MemPremises s) (q : Query) (eq : q.word = w)
    (matched : MatchesChipFull gb10 s.regs)
    {z final : IsaWitness.Std.State}
    (ran : (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
      .error (.User (.Error_Undefined ())) z)
    (entry : execHandler drawn.1 drawn.2 (.Error_Undefined ()) z =
      .error (.User (.Error_ExceptionTaken ())) final) :
    let target := undefTarget (el2Enabled z).1 ((Register.HCR_EL2.get z.regs).getLsbD 27)
    ∃ (before : IsaWitness.Std.State) (rec : ExceptionRecord), before.regs = z.regs ∧ before.mem = z.mem ∧
      rec.exceptype = .Exception_Uncategorized ∧ (target = EL1 ∨ target = EL2) ∧
      AArch64_TakeException target rec z.regs._PC 0 before =
        .error (.User (.Error_ExceptionTaken ())) final ∧
      Iesb.Receipt Iesb.entrySub target rec z.regs._PC 0 before final ∧
      final.regs.PSTATE.EL = target ∧
      final.regs.bank_BitVec_64 (elrOf target) = z.regs._PC := by
  intro target
  obtain ⟨_,out,_⟩ := gb10_sve_fetch_release (real := real) H reach mem q eq matched
  have phase := out.2.2
  rw [ran] at phase
  have live : CycleExecReady z := phase
  obtain ⟨cfg,_⟩ := gb10_sve_fetch_handler H reach mem q eq matched _ z ran rfl
  obtain ⟨step, security⟩ := (cycleExecReady_iff z).1 live
  have a64 : UsingAArch32 () z = .ok false z :=
    usingAArch32_false z step.user.aarch64 (by simp [step.user.aa64el0])
  obtain ⟨before,rec,same,routed,hty⟩ := undefinedCutTy z step.user.el0
  have ctx := branchTargetEntry_ctx z before same step.user step.off security.1 cfg.2.1
  have quiet := catchQuiet_of_off z before step.off same
  have handler : execHandler drawn.1 drawn.2 (.Error_Undefined ()) z = AArch64_UndefinedFault () z := by
    have trapped : ((IsSEE (.Error_Undefined ()) || IsUNDEFINED (.Error_Undefined ())) ||
        IsUNPREDICTABLE (.Error_Undefined ())) = true := rfl
    simp only [execHandler,trapped,ite_true,bind,EStateM.bind,a64,Bool.false_eq_true,ite_false]
  rw [handler,← undefinedFaultRoute_agrees,routed] at entry
  have receipt := ((Iesb.takeException_observed target rec z.regs._PC 0 before ctx quiet).2
    (.Error_ExceptionTaken ()) final entry).2
  have levels : target = EL1 ∨ target = EL2 := by
    unfold target
    rw [undefTarget_eq]
    split <;> simp
  refine ⟨before,rec,same.1,same.2.1,hty,levels,entry,receipt,?_,?_⟩
  · obtain ⟨_,_,_,_,_,hps,_⟩ := receipt
    simp only [hps, Exception.entryPState, apply_ite ProcState.EL, ite_self]
  · obtain ⟨_,_,_,helr,_⟩ := receipt
    exact helr
end IsaWitness.Chip.GB10
end
