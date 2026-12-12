/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveChangedFar
public import IsaWitness.Chip.GB10.SvePatternBranch
public import IsaWitness.Chip.GB10.SveReachedPc
public import IsaWitness.Chip.GB10.SveAbortEndSyndrome
import all IsaWitness.Std.Arch.Exception.Internal.Entry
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

theorem gb10_sve_changed_address {real : Type} [SailReal real]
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
      final.mem = z.mem ∧
      ∃ pa update, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,update) ∧
        sX.mem = applyUpdate c.ee s.mem update ∧
        (final.mem ≠ applyUpdate c.ee s.mem update →
          ex = .Error_ExceptionTaken () ∧ userEnd z = .ok () final ∧
          (final.regs.PSTATE.EL = EL1 ∨ final.regs.PSTATE.EL = EL2) ∧
          final.regs.bank_BitVec_64 (IsaWitness.Std.Exception.elrOf final.regs.PSTATE.EL) = s.regs._PC ∧
          ∃ (va : BitVec 64) (a : AccessDescriptor), a.acctype = .AccessType_SVE ∧
            SveAbortTrace va a (Register.SEE.set p.descriptor.seeIndex sX.regs) z ∧
            z.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf z.regs.PSTATE.EL) = va ∧
            final.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf final.regs.PSTATE.EL) = va) := by
  have paths := (gb10_sve_word_iff H matched aligned view p hp hit ok).2.1.mp above
  rcases paths with ⟨req,draw,taken⟩ | ⟨_,drawn,sF,sX,reach,_,ex,z,dec,path⟩
  · rw [sve_taken_no_word H draw taken] at obs
    cases obs
  obtain ⟨pa,update,tr,hm⟩ := (sve_stage_one_entry H reach aligned view).1
  have last : final.mem = z.mem := by
    obtain ⟨q,eq,_⟩ := sve_fetch_query w p hp hit
    rcases path with ⟨taken,done⟩ | ⟨rfl,entry⟩
    · have exEq : ex = .Error_ExceptionTaken () := by cases ex <;> first | rfl | contradiction
      subst ex
      exact (sve_end_memory (sve_taken_ready H reach q eq matched dec) done).1
    have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
    obtain ⟨_,_,_,hm,_,_,_,receipt,_⟩ := gb10_sve_undefined_trace H reach mem q eq matched dec entry
    obtain ⟨_,_,_,_,_,_,_,_,_,m,_⟩ := receipt
    exact m.trans hm
  refine ⟨drawn,sF,sX,z,ex,reach,dec,last,pa,update,tr,hm,?_⟩
  intro diff
  have changed : z.mem ≠ sX.mem := fun same => diff (last.trans (same.trans hm))
  obtain ⟨rfl,va,a,ty,trace,far,later⟩ := gb10_sve_changed_far H matched reach p hp hit dec changed
  rcases path with ⟨_,done⟩ | ⟨impossible,_⟩
  · obtain ⟨q,eq,_⟩ := sve_fetch_query w p hp hit
    have ep := sve_taken_ready H reach q eq matched dec
    have branch := gb10_sve_pattern_branch H matched reach p hp hit dec
    obtain ⟨levels,_,saved,_⟩ := sve_abort_end_syndrome trace ep branch done
    have pc : (Register.SEE.set p.descriptor.seeIndex sX.regs)._PC = s.regs._PC :=
      (sve_reached_pc H reach).1
    exact ⟨rfl,done,levels,saved.trans pc,va,a,ty,trace,far,later _ done⟩
  · cases impossible

end IsaWitness.Chip.GB10
end
