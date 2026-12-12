/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.SveExactPath
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesb
public import IsaWitness.Chip.GB10.SveAccessMemory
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

theorem sve_gate_mem (bti : Bool) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    {ex : exception} {z : State}
    (ran : (gate bti (EodCases.eodW bti (checkSVE .done))).run s =
      .error (.User ex) z) : z.mem = s.mem := by
  have sve : featureAt s.regs .FEAT_SVE = true :=
    featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)
  have on : enabled s.regs = true := by simp [enabled, sve]
  simp only [gate, testRegs, Prog.run_test, on, ite_true] at ran
  have access (bad : (checkSVE .done).run s = .error (.User ex) z) :
      z.mem = s.mem :=
    sve_access_memory s cfg phase encoding matched bad
  cases bti
  · exact access ran
  cases fault : btiFault s
  · apply access
    simpa only [EodCases.eodW, ite_true, Prog.run_test, fault, Bool.false_eq_true, ite_false] using ran
  · have sync : CycleSynchronousEntryConfig s.regs :=
      ⟨entryLivenessConfig_of_matches matched,gb10_no_tme matched,
        featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)⟩
    obtain ⟨after,before,el,rec,hFault,_,same,levels,kind,receipt,_⟩ :=
      Cycle.Proof.branchTargetException_call_taken (pcBits s) s phase sync encoding.not_t16
    simp only [EodCases.eodW, ite_true, Prog.run_test, fault, EodCases.bteCall, Prog.run_call,
      Call.run, Exc.run, hFault] at ran
    cases ran
    obtain ⟨_,_,_,_,_,_,_,_,_,hm,_⟩ := receipt
    exact hm.trans same.2.1

/-- The memory forms query vector length before checking the same gate. -/
theorem sve_length_gate_mem (bti : Bool) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    {ex : exception} {z : State}
    (ran : (withVL fun _ => gate bti (EodCases.eodW bti (checkSVE .done))).run s =
      .error (.User ex) z) : z.mem = s.mem := by
  let v := bumpsState (lengthSites (streaming s.regs) s.regs) s
  have same : v.regs = s.regs := bumpsState_regs _ _
  have cut : (gate bti (EodCases.eodW bti (checkSVE .done))).run v =
      .error (.User ex) z := by
    cases hs : streaming s.regs <;>
      simpa only [v,withVL,testRegs,Prog.run_test,hs,Bool.false_eq_true,ite_false,ite_true,
        lengthSetup_run,Prog.run_peek] using ran
  have result := sve_gate_mem bti v (same.symm ▸ cfg) (Decode.cycleExecReady_sameRegs same phase)
    (same.symm ▸ encoding) (same.symm ▸ matched) cut
  exact result.trans (frame _ _).1

end IsaWitness.Chip.GB10
end
