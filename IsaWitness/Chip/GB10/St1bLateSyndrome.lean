/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SvePatternAbort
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

/-- A taken exception after a partial store identifies the final syndrome
and the original faulting PC directly from the decoder result. -/
theorem gb10_sve_changed_taken {real : Type} [SailReal real]
    {w : BitVec 32} {s sF sX z final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s sF sX drawn w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (dec : (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
        .error (.User (.Error_ExceptionTaken ())) z)
    (done : userEnd z = .ok () final) (diff : z.mem ≠ sX.mem) :
    let el := final.regs.PSTATE.EL
    (el = EL1 ∨ el = EL2) ∧ final.regs.bank_BitVec_64 (elrOf el) = s.regs._PC ∧
    (∃ va a, SveAbortTrace va a (Register.SEE.set p.descriptor.seeIndex sX.regs) z) ∧
      final.mem = z.mem ∧
      ∃ (before : State) (rec : ExceptionRecord) (q : EntryQ) (d : EntryDraws),
        rec.exceptype = .Exception_DataAbort ∧
        AArch64_TakeException el rec s.regs._PC 0 before = .error (.User (.Error_ExceptionTaken ())) z ∧
        q.Reads el rec 0 before ∧ final.regs._PC = q.pc ∧
        final.regs.bank_BitVec_64 (esrOf el) = esrValue q rec ∧
        final.regs.bank_BitVec_64 (spsrOf el) = entrySpsr q rec d := by
  obtain ⟨query,eq,_⟩ := sve_fetch_query w p hp hit
  have ep := sve_taken_ready H reach query eq matched dec
  obtain ⟨_,va,a,trace⟩ := gb10_sve_pattern_abort H matched reach p hp hit dec diff
  have branch := gb10_sve_pattern_branch H matched reach p hp hit dec
  obtain ⟨levels,last,saved,before,rec,q,d,kind,_,actual,rest⟩ :=
    sve_abort_end_syndrome trace ep branch done
  have pc : (Register.SEE.set p.descriptor.seeIndex sX.regs)._PC = s.regs._PC :=
    (sve_reached_pc H reach).1
  rw [pc] at actual
  exact ⟨levels,saved.trans pc,⟨va,a,trace⟩,last,before,rec,q,d,kind,actual,rest⟩

end IsaWitness.Chip.GB10
end
