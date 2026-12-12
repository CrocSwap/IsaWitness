/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SvePatternGpr
public import IsaWitness.Chip.GB10.SvePatternNext
public import IsaWitness.Chip.GB10.SvePatternFlags
public import IsaWitness.Chip.GB10.SvePatternWrites
public import IsaWitness.Chip.GB10.SvePatternMemory
import all IsaWitness.Std.Cycle.OutcomeDefs
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate
set_option maxRecDepth 14000

/-- Control and effects of one top-level cycle, for any word matching the
eight SVE patterns. Only retirement can change general registers or NZCV.
Memory is compared with the state after the fetch translation update. -/
theorem gb10_sve_pattern_control {real : Type} [SailReal real]
    {w : BitVec 32} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value) :
    ∃ final, (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
      BttNotReset final.regs ∧
      ((final.regs.PSTATE.EL = EL0 ∧ cycleA64Word s = some w ∧
        final.regs._PC = s.regs._PC + 4#64 ∧
        (p.key = whileloKey ∨
          (final.regs.PSTATE.N = s.regs.PSTATE.N ∧ final.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
           final.regs.PSTATE.C = s.regs.PSTATE.C ∧ final.regs.PSTATE.V = s.regs.PSTATE.V)) ∧
        (∀ i : Fin 31, final.regs.gpr[i.val] ≠ s.regs.gpr[i.val] →
          p.key = cntbKey ∧ i.val = (w.extractLsb' 0 5).toNat) ∧
        (∀ i : Fin 16, final.regs._P[i] ≠ s.regs._P[i] →
          (p.key = whileloKey ∨ p.key = ptrueKey) ∧ i.val = (w.extractLsb' 0 4).toNat) ∧
        (∀ i : Fin 32, final.regs._Z[i] ≠ s.regs._Z[i] →
          (p.key = dupKey ∨ p.key = ld1bBrKey ∨ p.key = ld1bBiKey) ∧ i.val = (w.extractLsb' 0 5).toNat) ∧
        ∃ pa u, Translate.okResult (Translate.translate c (Translate.memOf s) fetchAccess s.regs._PC) =
          some (pa,u) ∧ (final.mem ≠ Translate.applyUpdate c.ee s.mem u →
            p.key = ld1bBrKey ∨ p.key = ld1bBiKey ∨ p.key = st1bBrKey ∨ p.key = st1bBiKey)) ∨
       (final.regs.PSTATE.EL ≠ EL0 ∧ final.regs.gpr = s.regs.gpr ∧
        final.regs.bank_BitVec_64 (Exception.elrOf final.regs.PSTATE.EL) = s.regs._PC ∧
        final.regs.PSTATE.N = s.regs.PSTATE.N ∧ final.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
        final.regs.PSTATE.C = s.regs.PSTATE.C ∧ final.regs.PSTATE.V = s.regs.PSTATE.V)) := by
  obtain ⟨final,ok,kept,_⟩ := gb10_sve_word_cycle (real := real) H matched aligned view p hp hit
  refine ⟨final,ok,kept,?_⟩
  by_cases user : final.regs.PSTATE.EL = EL0
  · obtain ⟨g,r,v⟩ := gb10_sve_pattern_writes H matched aligned view p hp hit ok user
    exact .inl ⟨user,(gb10_sve_word_retires H matched aligned view p hp hit ok user).1,
      gb10_sve_pattern_next H matched aligned view p hp hit ok user,
      gb10_sve_pattern_flags H matched aligned view p hp hit ok user,g,r,v,
      gb10_sve_pattern_memory H matched aligned view p hp hit ok user⟩
  exact .inr ⟨user,gb10_sve_pattern_gpr H matched aligned view p hp hit ok user,
    gb10_sve_pattern_saved H matched aligned view p hp hit ok user⟩

end IsaWitness.Chip.GB10
end
