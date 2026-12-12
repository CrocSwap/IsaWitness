/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SvePatternSaved
public import IsaWitness.Chip.GB10.SveStageOneEntry
public import IsaWitness.Chip.GB10.SveEndRegs
public import IsaWitness.Chip.GB10.SveEntryGprFrame
public import IsaWitness.Chip.GB10.SveInterruptGpr
import IsaWitness.Chip.GB10.SveArithmeticGpr
import IsaWitness.Chip.GB10.Ld1bBiTakenGpr
import IsaWitness.Chip.GB10.St1bBiTakenGpr
import IsaWitness.Chip.GB10.Ld1bBrTakenGpr
import IsaWitness.Chip.GB10.St1bBrTakenGpr
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000
/-- No exceptional exit of the eight SVE classes alters the general registers. -/
theorem gb10_sve_pattern_gpr {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (above : final.regs.PSTATE.EL ≠ EL0) :
    final.regs.gpr = s.regs.gpr := by
  have paths := (gb10_sve_word_iff H matched aligned view p hp hit ok).2.1.mp above
  rcases paths with ⟨req,draw,taken⟩ | ⟨_,drawn,sF,sX,reach,_,ex,z,dec,path⟩
  · exact gb10_sve_interrupt_gpr H matched aligned view ok (sve_taken_no_word H draw taken)
  have initial := (sve_stage_one_entry H reach aligned view).2.1
  rcases path with ⟨taken,done⟩ | ⟨rfl,entry⟩
  case inr =>
    obtain ⟨_,_,before,rec,same,_,receipt⟩ :=
      gb10_sve_pattern_undefined_return H matched reach p hp hit dec entry
    obtain ⟨_,regs⟩ := gb10_sve_pattern_undefined_regs H matched reach p hp hit dec
    rw [sve_entry_gpr receipt,same,regs]
    exact initial
  have exEq : ex = .Error_ExceptionTaken () := by cases ex <;> first | rfl | contradiction
  subst ex
  obtain ⟨q,eq,_,sel,_⟩ := sve_fetch_query w p hp hit
  have ep := sve_taken_ready H reach q eq matched dec
  rw [(sve_end_regs ep done).1,← initial]
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  have latch := inv.1.1.2.1.2
  have mt := sve_fetch_match H reach matched
  rw [← eq] at dec
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gb10_whilelo_taken_gpr q sX sel (sve_fetch_ready whilelo (by decide +kernel) rfl H reach)
      phase latch mt z dec
  · exact gb10_cntb_taken_gpr q sX sel (sve_fetch_ready cntb (by decide +kernel) rfl H reach)
      phase latch mt z dec
  · exact gb10_dup_taken_gpr q sX sel (sve_fetch_ready dup (by decide +kernel) rfl H reach)
      phase latch mt z dec
  · exact gb10_ptrue_taken_gpr q sX sel (sve_fetch_ready ptrue (by decide +kernel) rfl H reach)
      phase latch mt z dec
  · exact gb10_ld1bBr_taken_gpr q sX sel (sve_fetch_ready ld1bBr (by decide +kernel) rfl H reach)
      phase latch mt ram access inv z dec
  · exact gb10_ld1bBi_taken_gpr q sX sel (sve_fetch_ready ld1bBi (by decide +kernel) rfl H reach)
      phase latch mt ram access inv z dec
  · exact gb10_st1bBr_taken_gpr q sX sel (sve_fetch_ready st1bBr (by decide +kernel) rfl H reach)
      phase latch mt ram access inv z dec
  · exact gb10_st1bBi_taken_gpr q sX sel (sve_fetch_ready st1bBi (by decide +kernel) rfl H reach)
      phase latch mt ram access inv z dec

end IsaWitness.Chip.GB10
end
