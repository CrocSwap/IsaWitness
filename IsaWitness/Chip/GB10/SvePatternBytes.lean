/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SvePatternControl
public import IsaWitness.Chip.GB10.SvePatternPhysical
import all IsaWitness.Std.Cycle.OutcomeDefs
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate
set_option maxRecDepth 14000

/-- A translated little-endian word fixes the selected registry key and
the memory baseline for a returning SVE instruction. Preemption is allowed. -/
theorem gb10_sve_pattern_bytes {real : Type} [SailReal real]
    {w : BitVec 32} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0)
    {pa : Nat} {u : Option LeafUpdate} {b0 b1 b2 b3 : BitVec 8}
    (translated : okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,u))
    (h0 : (applyUpdate c.ee s.mem u).get? pa = some b0)
    (h1 : (applyUpdate c.ee s.mem u).get? (pa + 1) = some b1)
    (h2 : (applyUpdate c.ee s.mem u).get? (pa + 2) = some b2)
    (h3 : (applyUpdate c.ee s.mem u).get? (pa + 3) = some b3)
    (word : w = BitVec.append (BitVec.append (BitVec.append b3 b2) b1) b0)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value) :
    (∃ q : Query, q.word = w ∧ q.floor = -1 ∧ (decoder Empty).select q = some p.key ∧
      ∀ q' : Query, q'.word = w → (decoder Empty).select q' = some p.key) ∧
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
        (final.mem ≠ Translate.applyUpdate c.ee s.mem u →
            p.key = ld1bBrKey ∨ p.key = ld1bBiKey ∨ p.key = st1bBrKey ∨ p.key = st1bBiKey)) ∨
       (final.regs.PSTATE.EL ≠ EL0 ∧ final.regs.gpr = s.regs.gpr ∧
        final.regs.bank_BitVec_64 (Exception.elrOf final.regs.PSTATE.EL) = s.regs._PC ∧
        final.regs.PSTATE.N = s.regs.PSTATE.N ∧ final.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
        final.regs.PSTATE.C = s.regs.PSTATE.C ∧ final.regs.PSTATE.V = s.regs.PSTATE.V)) := by
  have view := (sve_pattern_physical H aligned w).2 ⟨pa,u,b0,b1,b2,b3,translated,h0,h1,h2,h3,word⟩
  obtain ⟨final,ok,kept,out⟩ := gb10_sve_pattern_control (real := real) H matched aligned view p hp hit
  refine ⟨sve_fetch_query w p hp hit,final,ok,kept,?_⟩
  rcases out with ⟨user,obs,pc,flags,g,r,v,pa',u',actual,mem⟩ | exc
  · rw [translated] at actual
    cases actual
    exact .inl ⟨user,obs,pc,flags,g,r,v,mem⟩
  exact .inr exc

end IsaWitness.Chip.GB10
end
