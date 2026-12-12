/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SvePatternMemory
public import IsaWitness.Chip.GB10.SveWordIff
public import IsaWitness.Chip.GB10.SveStageOneEntry
public import IsaWitness.Chip.GB10.SveStageOnePreempt
public import IsaWitness.Chip.GB10.SveEndMemory
public import IsaWitness.Chip.GB10.SveTakenReady
public import IsaWitness.Chip.GB10.SveUndefinedTrace
import IsaWitness.Chip.GB10.SveCountAccessMem
import IsaWitness.Chip.GB10.DupErrorMemory
import IsaWitness.Chip.GB10.PtrueErrorMemory
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesb
import all IsaWitness.Std.Cycle.OutcomeDefs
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

/-- A preempted instruction cannot apply even the fetch update. -/
theorem sve_preempt_memory {real : Type} [SailReal real]
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (absent : cycleA64Word s = none) : final.mem = s.mem := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,receipt,_⟩ := gb10_sve_stage_one_preempt H matched aligned view ok absent
  obtain ⟨_,_,_,_,_,_,_,_,_,m,_⟩ := receipt
  exact m

/-- Once the word is observed, an exceptional cycle retains exactly
the memory of the decoder error, even through Undefined entry. -/
theorem gb10_sve_pattern_error_mem {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (obs : cycleA64Word s = some w) (above : final.regs.PSTATE.EL ≠ EL0) :
    ∃ drawn sF sX z ex, ReachExec s sF sX drawn w ∧
      (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z ∧
      final.mem = z.mem := by
  have paths := (gb10_sve_word_iff H matched aligned view p hp hit ok).2.1.mp above
  rcases paths with ⟨req,draw,taken⟩ | ⟨_,drawn,sF,sX,reach,_,ex,z,dec,path⟩
  · rw [sve_taken_no_word H draw taken] at obs
    cases obs
  obtain ⟨q,eq,_⟩ := sve_fetch_query w p hp hit
  refine ⟨drawn,sF,sX,z,ex,reach,dec,?_⟩
  rcases path with ⟨taken,done⟩ | ⟨rfl,entry⟩
  · have exEq : ex = .Error_ExceptionTaken () := by cases ex <;> first | rfl | contradiction
    subst ex
    exact (sve_end_memory (sve_taken_ready H reach q eq matched dec) done).1
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨_,_,_,hm,_,_,_,receipt,_⟩ := gb10_sve_undefined_trace H reach mem q eq matched dec entry
  obtain ⟨_,_,_,_,_,_,_,_,_,m,_⟩ := receipt
  exact m.trans hm

/-- For any observed cycle, only a load or store can change memory
beyond the instruction fetch update. This includes exceptional exits. -/
theorem gb10_sve_pattern_footprint {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (obs : cycleA64Word s = some w) :
    ∃ pa u, Translate.okResult (Translate.translate c (Translate.memOf s) fetchAccess s.regs._PC) =
      some (pa,u) ∧
      (final.mem ≠ Translate.applyUpdate c.ee s.mem u →
        p.key = ld1bBrKey ∨ p.key = ld1bBiKey ∨ p.key = st1bBrKey ∨ p.key = st1bBiKey) := by
  by_cases user : final.regs.PSTATE.EL = EL0
  · exact gb10_sve_pattern_memory H matched aligned view p hp hit ok user
  obtain ⟨_,_,sX,t,ex,reach,dec,last⟩ :=
    gb10_sve_pattern_error_mem H matched aligned view p hp hit ok obs user
  obtain ⟨⟨pa,u,translated,first⟩,_⟩ := sve_stage_one_entry H reach aligned view
  refine ⟨pa,u,translated,?_⟩
  rw [last,← first]
  intro changed
  obtain ⟨q,eq,_,sel,_⟩ := sve_fetch_query w p hp hit
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  have latch := inv.1.1.2.1.2
  have mt := sve_fetch_match H reach matched
  rw [← eq] at dec
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have ready := sve_fetch_ready whilelo (by decide +kernel) rfl H reach
    exact False.elim (changed (gb10_whilelo_access_mem q sX sel ready phase latch mt inv t dec))
  · have ready := sve_fetch_ready cntb (by decide +kernel) rfl H reach
    exact False.elim (changed (gb10_cntb_access_mem q sX sel ready phase latch mt t dec))
  · have ready := sve_fetch_ready dup (by decide +kernel) rfl H reach
    exact False.elim (changed (gb10_dup_error_memory q sX sel ready phase latch mt inv t dec))
  · have ready := sve_fetch_ready ptrue (by decide +kernel) rfl H reach
    exact False.elim (changed (gb10_ptrue_access_mem q sX sel ready phase latch mt inv t dec))
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr rfl))

end IsaWitness.Chip.GB10
end
