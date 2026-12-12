/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SvePatternException
import IsaWitness.Chip.GB10.SveArithmeticSaved
import IsaWitness.Chip.GB10.Ld1bBiTakenSaved
import IsaWitness.Chip.GB10.St1bBiTakenSaved
import IsaWitness.Chip.GB10.Ld1bBrTakenSaved
import IsaWitness.Chip.GB10.St1bBrTakenSaved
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
/-- Every exceptional exit saves the original PC and preserves NZCV,
including interrupts, invalid operands, stack alignment faults and data aborts. -/
theorem gb10_sve_pattern_saved {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (above : final.regs.PSTATE.EL ≠ EL0) :
    final.regs.bank_BitVec_64 (Exception.elrOf final.regs.PSTATE.EL) = s.regs._PC ∧
    final.regs.PSTATE.N = s.regs.PSTATE.N ∧ final.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    final.regs.PSTATE.C = s.regs.PSTATE.C ∧ final.regs.PSTATE.V = s.regs.PSTATE.V := by
  apply gb10_sve_pattern_exception H matched aligned view p hp hit ok above
  intro sF sX z drawn reach bad
  obtain ⟨q,eq,_,sel,_⟩ := sve_fetch_query w p hp hit
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  have latch := inv.1.1.2.1.2
  have mt := sve_fetch_match H reach matched
  rw [← eq] at bad
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gb10_whilelo_taken_saved q sX sel (sve_fetch_ready whilelo (by decide +kernel) rfl H reach)
      phase latch mt z bad
  · exact gb10_cntb_taken_saved q sX sel (sve_fetch_ready cntb (by decide +kernel) rfl H reach)
      phase latch mt z bad
  · exact gb10_dup_taken_saved q sX sel (sve_fetch_ready dup (by decide +kernel) rfl H reach)
      phase latch mt z bad
  · exact gb10_ptrue_taken_saved q sX sel (sve_fetch_ready ptrue (by decide +kernel) rfl H reach)
      phase latch mt z bad
  · exact gb10_ld1bBr_taken_saved q sX sel (sve_fetch_ready ld1bBr (by decide +kernel) rfl H reach)
      phase latch mt ram access inv z bad
  · exact gb10_ld1bBi_taken_saved q sX sel (sve_fetch_ready ld1bBi (by decide +kernel) rfl H reach)
      phase latch mt ram access inv z bad
  · exact gb10_st1bBr_taken_saved q sX sel (sve_fetch_ready st1bBr (by decide +kernel) rfl H reach)
      phase latch mt ram access inv z bad
  · exact gb10_st1bBi_taken_saved q sX sel (sve_fetch_ready st1bBi (by decide +kernel) rfl H reach)
      phase latch mt ram access inv z bad

end IsaWitness.Chip.GB10
end
