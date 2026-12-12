/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveWordIff
public import IsaWitness.Chip.GB10.SveMappedNext
import IsaWitness.Chip.GB10.DupStageOnePc
import IsaWitness.Chip.GB10.PtrueStageOnePc
import IsaWitness.Chip.GB10.Ld1bBrStageOnePc
import IsaWitness.Chip.GB10.St1bBrStageOnePc
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate
set_option maxRecDepth 14000


/-- A return to EL0 advances by one instruction for any supported SVE mask. -/
theorem gb10_sve_pattern_next {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    final.regs._PC = s.regs._PC + 4#64 := by
  obtain ⟨_,_,_,sX,reach,_,t,u,hDec,hPmu,hEnd⟩ :=
    gb10_sve_word_retires H matched aligned view p hp hit ok user
  obtain ⟨q,eq,_,sel,_⟩ := sve_fetch_query w p hp hit
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  have live := (gb10_sve_fetch_release (real := real) H reach mem q eq matched).2.1.2.2
  rw [hDec, cycleOutcomeReady_ok_iff] at live
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  have latch := inv.1.1.2.1.2
  have mt := sve_fetch_match H reach matched
  obtain ⟨pc,branch⟩ := sve_reached_pc H reach
  have frame : t.regs._PC = sX.regs._PC ∧ t.regs.__BranchTaken = sX.regs.__BranchTaken ∧
      ThisInstrA64 t.regs := by
    rw [← eq] at hDec
    simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have ready := sve_fetch_ready whilelo (by decide +kernel) rfl H reach
      exact gb10_whilelo_stage_one_pc q sX sel ready phase latch mt inv t hDec
    · have ready := sve_fetch_ready cntb (by decide +kernel) rfl H reach
      exact gb10_cntb_stage_one_pc q sX sel ready phase latch mt inv t hDec
    · have ready := sve_fetch_ready dup (by decide +kernel) rfl H reach
      exact gb10_dup_stage_one_pc q sX sel ready phase latch mt inv t hDec
    · have ready := sve_fetch_ready ptrue (by decide +kernel) rfl H reach
      exact gb10_ptrue_stage_one_pc q sX sel ready phase latch mt inv t hDec
    · have ready := sve_fetch_ready ld1bBr (by decide +kernel) rfl H reach
      exact gb10_ld1bBr_stage_one_pc q sX sel ready phase latch mt ram access inv t hDec
    · have ready := sve_fetch_ready ld1bBi (by decide +kernel) rfl H reach
      exact gb10_ld1bBi_stage_one_pc q sX sel ready phase latch mt ram access inv t hDec
    · have ready := sve_fetch_ready st1bBr (by decide +kernel) rfl H reach
      exact gb10_st1bBr_stage_one_pc q sX sel ready phase latch mt ram access inv t hDec
    · have ready := sve_fetch_ready st1bBi (by decide +kernel) rfl H reach
      rw [gb10_st1bBi_stage_one_frame q sX sel ready phase latch mt ram access inv t hDec]
      exact ⟨rfl,rfl,thisInstrA64_iff.2 (thisInstrA64_iff.1 latch)⟩
  rw [sve_retired_pc live frame.2.2 (frame.2.1.trans branch) hPmu hEnd,frame.1,pc]

end IsaWitness.Chip.GB10
end
