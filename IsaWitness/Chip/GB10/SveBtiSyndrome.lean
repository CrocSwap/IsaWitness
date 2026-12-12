/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.EntryEsrClass
public import IsaWitness.Chip.GB10.SveGateReturn
import all IsaWitness.Std.Arch.Exception.Internal.AbortHandoff
public import IsaWitness.Chip.GB10.SveGateReceipt
public import IsaWitness.Chip.GB10.SveAccessTrace
import all IsaWitness.Std.Cycle.Proof.S3ExcCalls
import all IsaWitness.Std.Cycle.Defs
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import all IsaWitness.Chip.GB10.SveMemoryTerminal
import IsaWitness.Chip.GB10.ReleaseMemoryFaultOutcome
public import IsaWitness.Chip.GB10.SveMemoryRelease
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarMemoryExecuteBtt
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
import all IsaWitness.Std.Kit.ReadyBtiStep
public import IsaWitness.Chip.GB10.SveLengthTerminal
public import IsaWitness.Chip.GB10.SveMemoryDecode
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarRegisterOffsetBtt
import all IsaWitness.Chip.GB10.BtiLiveness
public import IsaWitness.Chip.GB10.SveCntdTerminal
import all IsaWitness.Chip.GB10.SveCntdTerminal
public import IsaWitness.Chip.GB10.SveCntdAccess
public import IsaWitness.Chip.GB10.SveCntdTrap
import all IsaWitness.Chip.GB10.FpEntryLiveness
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SimdShiftRetry
import all IsaWitness.Std.UserView.Decode.Forms.Internal.EodProgramNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.A64EL0
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SeeRetry
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Kit.GprResult

import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.BtiStep
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.SveAccess IsaWitness.Std.SveCount IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1700000

open Forms.Sve LdstKit

open BtiStep
open IsaWitness.Std.Exception

/-- A firing BTI guard takes priority over every continuation. The target
ESR bank reports EC 0x0D and the ELR points to the faulting instruction. -/
theorem sve_bti_syndrome (s : State) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (fault : btiFault s = true) :
    ∃ z : State, (∀ next, (gate true (EodCases.eodW true next)).run s =
      .error (.User (.Error_ExceptionTaken ())) z) ∧
      SveGateReceipt s.regs z ∧ CycleEpilogueReady z ∧ z.regs.PSTATE.EL ≠ EL0 ∧
      z.regs.bank_BitVec_64 (elrOf z.regs.PSTATE.EL) = s.regs._PC ∧
      ((z.regs.bank_BitVec_64 (esrOf z.regs.PSTATE.EL)).toNat >>> 26) % 64 = 0x0D ∧
      ∃ (before : State) (rec : ExceptionRecord) (q : EntryQ), before.regs = s.regs ∧
        rec.exceptype = .Exception_BranchTarget ∧ q.Reads z.regs.PSTATE.EL rec 0 before ∧
        z.regs.bank_BitVec_64 (esrOf z.regs.PSTATE.EL) = esrValue q rec := by
  have sve : featureAt s.regs .FEAT_SVE = true :=
    featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)
  have on : enabled s.regs = true := by simp [enabled, sve]
  have sync : CycleSynchronousEntryConfig s.regs :=
    ⟨entryLivenessConfig_of_matches matched,gb10_no_tme matched,
      featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)⟩
  obtain ⟨z,before,el,rec,hFault,ready,same,levels,kind,receipt,_⟩ :=
    Cycle.Proof.branchTargetException_call_taken (pcBits s) s phase sync encoding.not_t16
  have trace : SveGateReceipt s.regs z := .inr ⟨el,rec,before,same.1,levels,kind,receipt⟩
  obtain ⟨ne,saved,_⟩ := sve_gate_return trace
  have report : reports rec = true := by unfold reports; rw [kind]; rfl
  obtain ⟨level,ec⟩ := Cycle.Proof.entryEsr_class_of_receipt receipt levels
    (userCtx_congr ((cycleExecReady_iff _).1 phase).1.user same.1)
    (same.1.symm ▸ encoding.not_t16) (ec := 0x0D) (by rw [kind]; rfl) (by rw [kind]; rfl) report
  refine ⟨z,?_,trace,ready,ne,saved,?_,?_⟩
  · intro next
    simp only [gate, testRegs, Prog.run_test, on, ite_true,EodCases.eodW, fault,
      EodCases.bteCall, Prog.run_call, Call.run, Exc.run, hFault]
  · have bank : Release.Boundary.entryEsr z = z.regs.bank_BitVec_64 (esrOf z.regs.PSTATE.EL) := by
      unfold Release.Boundary.entryEsr
      rcases levels with rfl | rfl <;> simp [level,esrOf]
    rw [bank] at ec
    exact ec
  · obtain ⟨q,_,reads,_,_,_,_,esr,_⟩ := receipt
    rw [level]
    exact ⟨before,rec,q,same.1,kind,reads,esr report⟩

end IsaWitness.Chip.GB10
end
