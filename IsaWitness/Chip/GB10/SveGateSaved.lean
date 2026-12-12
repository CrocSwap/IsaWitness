/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveGateBranch
public import IsaWitness.Chip.GB10.SveMemoryAccessTrace
public import IsaWitness.Chip.GB10.SveGateReturn
public import IsaWitness.Chip.GB10.SveTakenEnd
public import IsaWitness.Chip.GB10.SveGateEnd
public import IsaWitness.Chip.GB10.SveTrapFlags
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Kit.ReadyBtiStep
import all IsaWitness.Std.Model.SimdAccess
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

theorem sve_gate_saved (bti : Bool) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    {z : State}
    (ran : (gate bti (EodCases.eodW bti (checkSVE .done))).run s =
      .error (.User (.Error_ExceptionTaken ())) z) :
    z.regs.bank_BitVec_64 (elrOf z.regs.PSTATE.EL) = s.regs._PC ∧
    z.regs.PSTATE.N = s.regs.PSTATE.N ∧ z.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    z.regs.PSTATE.C = s.regs.PSTATE.C ∧ z.regs.PSTATE.V = s.regs.PSTATE.V := by
  have h := sve_gate_trace bti s cfg phase encoding matched ran
  exact ⟨(sve_gate_return h).2.1,sve_trap_flags (.inl h)⟩

theorem sve_memory_gate_saved (bti : Bool) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    {z : State}
    (ran : (withVL fun _ => gate bti (EodCases.eodW bti (checkSVE .done))).run s =
      .error (.User (.Error_ExceptionTaken ())) z) :
    z.regs.bank_BitVec_64 (elrOf z.regs.PSTATE.EL) = s.regs._PC ∧
    z.regs.PSTATE.N = s.regs.PSTATE.N ∧ z.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    z.regs.PSTATE.C = s.regs.PSTATE.C ∧ z.regs.PSTATE.V = s.regs.PSTATE.V := by
  have h := sve_memory_access_trace bti s cfg phase encoding matched ran
  exact ⟨(sve_gate_return h).2.1,sve_trap_flags (.inl h)⟩

end IsaWitness.Chip.GB10
end
