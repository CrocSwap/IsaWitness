/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Chip.GB10.VheWitness
public import IsaWitness.Std.Arch.Exception.Internal.EretObserved
import IsaWitness.Std.Kit.Core.ObservationFrame

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Chip.GB10

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

/-- The measured VHE configuration at the EL2 return boundary. -/
public noncomputable def eretWitnessState : State :=
  let s := vheWitness (-1)
  { s with regs := { s.regs with PSTATE := { s.regs.PSTATE with EL := 2#2 } } }

private noncomputable abbrev pre := eretWitnessState
private noncomputable abbrev run := AArch64_ExceptionReturn 4#64 0#64 pre
private noncomputable abbrev post := stateOf run

private theorem pre_matches : MatchesChipCensus gb10 pre.regs := by
  obtain ⟨i, hm, hi, hc⟩ := vheWitnessMatches (-1)
  exact ⟨i, hm, hi, ⟨hc.paBits, hc.pmuCounters, hc.debugResources, hc.zeroBlock⟩⟩

private theorem pre_context : Iesb.EretCtx 0#64 pre :=
  (Iesb.eretCtx_iff _ _).mpr ⟨rfl, rfl, by decide, rfl, Or.inl rfl, .SS_NonSecure,
    stateOf (SecurityStateAtEL 2#2 pre), rfl, rfl, rfl, rfl, rfl⟩

private theorem return_ok : run = .ok () post := rfl

/-- With IESB active on GB10, the model returns from EL2 to AArch64 EL0 at address 4.
The return announces its branch and sets the local event register, without changing memory or tags. -/
public theorem gb10_iesb_eret :
    let s := eretWitnessState
    MatchesChipCensus gb10 s.regs ∧ Iesb.EretCtx 0#64 s ∧ CatchQuiet s ∧
    Query (HaveIESB ()) s true ∧ Query (HaveDoubleFaultExt ()) s true ∧
    _get_SCTLRType_IESB (Register.SCTLR_EL2.get s.regs) = 1#1 ∧
    Register.EventRegister.get s.regs = 0#1 ∧
    ∃ t : State, AArch64_ExceptionReturn 4#64 0#64 s = .ok () t ∧
      t.regs.PSTATE.EL = 0#2 ∧ t.regs.PSTATE.nRW = 0#1 ∧ t.regs._PC = 4#64 ∧
      t.regs.Branchtypetaken = .BranchType_ERET ∧ Register.EventRegister.get t.regs = 1#1 ∧
      t.mem = s.mem ∧ t.tags = s.tags := by
  refine ⟨pre_matches, pre_context, ?_, ?_, ?_, ?_, ?_, post, return_ok, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rfl

/-- The measured GB10 return also inhabits the generic architectural receipt. -/
public theorem gb10_eret_receipt :
    ∃ t : State, AArch64_ExceptionReturn 4#64 0#64 eretWitnessState = .ok () t ∧
      Iesb.EretReceipt 0#64 eretWitnessState t := by
  obtain ⟨_, ctx, quiet, _, _, _, _, t, run, _⟩ := gb10_iesb_eret
  exact ⟨t, run, Iesb.eretReceipt_of_ok ctx quiet run⟩

end IsaWitness.Chip.GB10

