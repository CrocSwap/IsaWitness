/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SvePatternUndefinedMemory
public import IsaWitness.Chip.GB10.SveAbortEndSyndrome
public import IsaWitness.Chip.GB10.SvePatternBranch
public import IsaWitness.Chip.GB10.SveReachedPc
import all IsaWitness.Std.Arch.Exception.Internal.Entry
import all IsaWitness.Std.Cycle.OutcomeDefs
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000
open IsaWitness.Std.Exception

/-- An observed SVE instruction that exits user mode with memory different
from the translated fetch image took a data abort. Its final syndrome,
vector PC and saved status come from the very same exception entry. -/
theorem gb10_sve_pattern_syndrome {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (obs : cycleA64Word s = some w) (above : final.regs.PSTATE.EL ≠ EL0)
    {pa : Nat} {u : Option LeafUpdate}
    (translated : okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,u))
    (changed : final.mem ≠ applyUpdate c.ee s.mem u) :
    let el := final.regs.PSTATE.EL
    (el = EL1 ∨ el = EL2) ∧ final.regs.bank_BitVec_64 (elrOf el) = s.regs._PC ∧
    ∃ drawn sF sX z va a, ReachExec s sF sX drawn w ∧
      sX.mem = applyUpdate c.ee s.mem u ∧
      (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
        .error (.User (.Error_ExceptionTaken ())) z ∧ userEnd z = .ok () final ∧
      SveAbortTrace va a (Register.SEE.set p.descriptor.seeIndex sX.regs) z ∧
      final.mem = z.mem ∧
      ∃ (before : State) (rec : ExceptionRecord) (q : EntryQ) (d : EntryDraws),
        rec.exceptype = .Exception_DataAbort ∧
        AArch64_TakeException el rec s.regs._PC 0 before = .error (.User (.Error_ExceptionTaken ())) z ∧
        q.Reads el rec 0 before ∧ final.regs._PC = q.pc ∧
        final.regs.bank_BitVec_64 (esrOf el) = esrValue q rec ∧
        final.regs.bank_BitVec_64 (spsrOf el) = entrySpsr q rec d := by
  have paths := (gb10_sve_word_iff H matched aligned view p hp hit ok).2.1.mp above
  rcases paths with ⟨req,draw,taken⟩ | ⟨_,drawn,sF,sX,reach,_,ex,z,dec,path⟩
  · rw [sve_taken_no_word H draw taken] at obs
    cases obs
  obtain ⟨⟨pa',u',tr,first⟩,_⟩ := sve_stage_one_entry H reach aligned view
  rw [translated] at tr
  cases tr
  rcases path with ⟨taken,done⟩ | ⟨rfl,entry⟩
  case inr =>
    obtain ⟨last,same,_⟩ := gb10_sve_pattern_undefined_memory H matched aligned view reach p hp hit dec entry
    exact False.elim (changed (last.trans (same.trans first)))
  have exEq : ex = .Error_ExceptionTaken () := by cases ex <;> first | rfl | contradiction
  subst ex
  obtain ⟨query,eq,_⟩ := sve_fetch_query w p hp hit
  have ep := sve_taken_ready H reach query eq matched dec
  have diff : z.mem ≠ sX.mem := fun h => changed ((sve_end_memory ep done).1.trans (h.trans first))
  obtain ⟨_,va,a,trace⟩ := gb10_sve_pattern_abort H matched reach p hp hit dec diff
  have branch := gb10_sve_pattern_branch H matched reach p hp hit dec
  obtain ⟨levels,last,saved,before,rec,q,d,kind,_,actual,rest⟩ :=
    sve_abort_end_syndrome trace ep branch done
  have pc : (Register.SEE.set p.descriptor.seeIndex sX.regs)._PC = s.regs._PC :=
    (sve_reached_pc H reach).1
  rw [pc] at actual
  exact ⟨levels,saved.trans pc,drawn,sF,sX,z,va,a,reach,first,dec,done,trace,last,
    before,rec,q,d,kind,actual,rest⟩

end IsaWitness.Chip.GB10
end
