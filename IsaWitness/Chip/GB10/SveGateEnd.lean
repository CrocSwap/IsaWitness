/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveGateBranch
public import IsaWitness.Chip.GB10.SveMemoryAccessTrace
public import IsaWitness.Chip.GB10.SveGateReturn
public import IsaWitness.Chip.GB10.SveTakenEnd
import all IsaWitness.Std.Arch.Exception.Internal.Entry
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

theorem sve_memory_gate_branch (bti : Bool) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    {z : State}
    (ran : (withVL fun _ => gate bti (EodCases.eodW bti (checkSVE .done))).run s =
      .error (.User (.Error_ExceptionTaken ())) z) : z.regs.__BranchTaken = true := by
  let v := bumpsState (lengthSites (streaming s.regs) s.regs) s
  have same : v.regs = s.regs := bumpsState_regs _ _
  have cut : (gate bti (EodCases.eodW bti (checkSVE .done))).run v =
      .error (.User (.Error_ExceptionTaken ())) z := by
    cases hs : streaming s.regs <;>
      simpa only [v,withVL,testRegs,Prog.run_test,hs,Bool.false_eq_true,ite_false,ite_true,
        lengthSetup_run,Prog.run_peek] using ran
  exact sve_gate_branch bti v (same.symm ▸ cfg) (Decode.cycleExecReady_sameRegs same phase)
    (same.symm ▸ encoding) (same.symm ▸ matched) cut


theorem sve_gate_receipt_end {s z final : State} (gate : SveGateReceipt s.regs z)
    (branch : z.regs.__BranchTaken = true) (ep : CycleEpilogueReady z)
    (done : userEnd z = .ok () final) :
    final.regs._PC = z.regs._PC ∧ final.regs.PSTATE.EL = z.regs.PSTATE.EL ∧
    final.regs.bank_BitVec_64 (elrOf final.regs.PSTATE.EL) = s.regs._PC := by
  obtain ⟨pc,el,e1,e2,e3⟩ := sve_taken_end ep branch done
  have saved := (sve_gate_return gate).2.1
  refine ⟨pc,el,Eq.trans ?_ saved⟩
  rw [el]
  unfold elrOf
  split <;> assumption

theorem sve_gate_end (bti : Bool) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    {z final : State}
    (ran : (gate bti (EodCases.eodW bti (checkSVE .done))).run s =
      .error (.User (.Error_ExceptionTaken ())) z)
    (ep : CycleEpilogueReady z) (done : userEnd z = .ok () final) :
    final.regs._PC = z.regs._PC ∧ final.regs.PSTATE.EL = z.regs.PSTATE.EL ∧
    final.regs.bank_BitVec_64 (elrOf final.regs.PSTATE.EL) = s.regs._PC := by
  exact sve_gate_receipt_end (s := s) (sve_gate_trace bti s cfg phase encoding matched ran)
    (sve_gate_branch bti s cfg phase encoding matched ran) ep done

theorem sve_memory_gate_end (bti : Bool) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    {z final : State}
    (ran : (withVL fun _ => gate bti (EodCases.eodW bti (checkSVE .done))).run s =
      .error (.User (.Error_ExceptionTaken ())) z)
    (ep : CycleEpilogueReady z) (done : userEnd z = .ok () final) :
    final.regs._PC = z.regs._PC ∧ final.regs.PSTATE.EL = z.regs.PSTATE.EL ∧
    final.regs.bank_BitVec_64 (elrOf final.regs.PSTATE.EL) = s.regs._PC := by
  exact sve_gate_receipt_end (s := s) (sve_memory_access_trace bti s cfg phase encoding matched ran)
    (sve_memory_gate_branch bti s cfg phase encoding matched ran) ep done

end IsaWitness.Chip.GB10
end
