/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SvePatternFootprint
public import IsaWitness.Chip.GB10.SveAbortTrace
import IsaWitness.Chip.GB10.Ld1bBrErrorMemory
import IsaWitness.Chip.GB10.Ld1bBiAbortMemory
import IsaWitness.Chip.GB10.St1bBrErrorAccess
import IsaWitness.Chip.GB10.St1bBiAbortMemory
import IsaWitness.Chip.GB10.SveCountAccessMem
import IsaWitness.Chip.GB10.DupErrorMemory
import IsaWitness.Chip.GB10.PtrueErrorMemory
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesb
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2

import all IsaWitness.Std.Cycle.Proof.Sve.S3ByteQ
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000
/-- Any memory change during a failing decoder execution comes with an actual data abort. -/
theorem gb10_sve_changed_access {real : Type} [SailReal real]
    {w : BitVec 32}
    {s sF sX z : State} {drawn : __InstrEnc × BitVec 32} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s sF sX drawn w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    {ex : exception}
    (bad : (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z)
    (changed : z.mem ≠ sX.mem) :
    ex = .Error_ExceptionTaken () ∧
    ∃ (va : BitVec 64) (a : AccessDescriptor), a.acctype = .AccessType_SVE ∧ SveAbortTrace va a (Register.SEE.set p.descriptor.seeIndex sX.regs) z := by
  obtain ⟨q,eq,_,sel,_⟩ := sve_fetch_query w p hp hit
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  have latch := inv.1.1.2.1.2
  have mt := sve_fetch_match H reach matched
  rw [← eq] at bad
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have ready := sve_fetch_ready whilelo (by decide +kernel) rfl H reach
    exact False.elim (changed (gb10_whilelo_access_mem q sX sel ready phase latch mt inv z bad))
  · have ready := sve_fetch_ready cntb (by decide +kernel) rfl H reach
    exact False.elim (changed (gb10_cntb_access_mem q sX sel ready phase latch mt z bad))
  · have ready := sve_fetch_ready dup (by decide +kernel) rfl H reach
    exact False.elim (changed (gb10_dup_error_memory q sX sel ready phase latch mt inv z bad))
  · have ready := sve_fetch_ready ptrue (by decide +kernel) rfl H reach
    exact False.elim (changed (gb10_ptrue_access_mem q sX sel ready phase latch mt inv z bad))
  · have ready := sve_fetch_ready ld1bBr (by decide +kernel) rfl H reach
    obtain ⟨tk,_,_,_,_,_,regs,_,_,hq,_,_,_,_,_,_,_,_,_,trace⟩ :=
      Or.resolve_left (gb10_ld1bBr_fault_walk q sX sel ready phase latch mt ram access inv z bad) changed
    rw [regs] at trace
    exact ⟨tk,_,_,hq.2.1,trace⟩
  · have ready := sve_fetch_ready ld1bBi (by decide +kernel) rfl H reach
    obtain ⟨tk,_,_,_,_,regs,_,hq,_,_,_,_,_,_,_,_,_,_,trace,_⟩ :=
      Or.resolve_left (gb10_ld1bBi_abort_memory q sX sel ready phase latch mt ram access inv z bad) changed
    rw [regs] at trace
    exact ⟨tk,_,_,hq.2.1,trace⟩
  · have ready := sve_fetch_ready st1bBr (by decide +kernel) rfl H reach
    exact Or.resolve_left (gb10_st1bBr_error_access q sX sel ready phase latch mt ram access inv z bad) changed
  · have ready := sve_fetch_ready st1bBi (by decide +kernel) rfl H reach
    obtain ⟨tk,_,_,_,_,_,regs,_,hq,_,_,_,_,_,_,_,_,_,trace,_⟩ :=
      Or.resolve_left (gb10_st1bBi_abort_memory q sX sel ready phase latch mt ram access inv z bad) changed
    rw [regs] at trace
    exact ⟨tk,_,_,hq.2.1,trace⟩

end IsaWitness.Chip.GB10
end
