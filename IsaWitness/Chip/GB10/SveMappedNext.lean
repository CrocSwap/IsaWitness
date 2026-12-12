/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
public import IsaWitness.Chip.GB10.SveTopOutcome
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
public import IsaWitness.Chip.GB10.SveStageOneFrame
public import IsaWitness.Chip.GB10.SveReachedPc
public import IsaWitness.Chip.GB10.SveRetiredPc
public import IsaWitness.Chip.GB10.CntbStageOnePc
public import IsaWitness.Chip.GB10.WhileloStageOnePc
public import IsaWitness.Chip.GB10.Ld1bBiStageOnePc
public import IsaWitness.Chip.GB10.St1bBiStageOneIdle
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Chip.GB10.SveStageOneRetires
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate
set_option maxRecDepth 14000


theorem sve_mapped_next {real : Type} [SailReal real]
    {s sF sX t u final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {w : BitVec 32} {k : Key model} {drawn : __InstrEnc × BitVec 32}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn w)
    (matched : MatchesChipFull gb10 s.regs) (mem : Mem.Store.MemPremises s)
    (q : Query) (eq : q.word = w) (sel : (decoder Empty).select q = some k)
    (keys : k = cntbKey ∨ k = whileloKey ∨ k = ld1bBiKey ∨ k = st1bBiKey)
    (hDec : (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .ok () t)
    (hPmu : PMUEvent PMU_EVENT_INST_RETIRED t = .ok () u) (hEnd : userEnd u = .ok () final) :
    final.regs._PC = s.regs._PC + 4#64 := by
  have live := (gb10_sve_fetch_release (real := real) H reach mem q eq matched).2.1.2.2
  rw [hDec, cycleOutcomeReady_ok_iff] at live
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  have latch := inv.1.1.2.1.2
  have mt := sve_fetch_match H reach matched
  obtain ⟨pc,branch⟩ := sve_reached_pc H reach
  have frame : t.regs._PC = sX.regs._PC ∧ t.regs.__BranchTaken = sX.regs.__BranchTaken ∧
      ThisInstrA64 t.regs := by
    rw [← eq] at hDec
    rcases keys with rfl | rfl | rfl | rfl
    · have ready := sve_fetch_ready cntb (by decide +kernel) rfl H reach
      exact gb10_cntb_stage_one_pc q sX sel ready phase latch mt inv t hDec
    · have ready := sve_fetch_ready whilelo (by decide +kernel) rfl H reach
      exact gb10_whilelo_stage_one_pc q sX sel ready phase latch mt inv t hDec
    · have ready := sve_fetch_ready ld1bBi (by decide +kernel) rfl H reach
      exact gb10_ld1bBi_stage_one_pc q sX sel ready phase latch mt ram access inv t hDec
    · have ready := sve_fetch_ready st1bBi (by decide +kernel) rfl H reach
      rw [gb10_st1bBi_stage_one_frame q sX sel ready phase latch mt ram access inv t hDec]
      exact ⟨rfl,rfl,thisInstrA64_iff.2 (thisInstrA64_iff.1 latch)⟩
  rw [sve_retired_pc live frame.2.2 (frame.2.1.trans branch) hPmu hEnd,frame.1,pc]

end IsaWitness.Chip.GB10
end
