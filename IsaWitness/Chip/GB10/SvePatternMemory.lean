/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SvePatternFrame
public import IsaWitness.Chip.GB10.SveStageOneEntry
import IsaWitness.Chip.GB10.CntbDecodeMemory
import IsaWitness.Chip.GB10.DupDecodeMemory
import IsaWitness.Chip.GB10.WhileloDecodeMemory
import IsaWitness.Chip.GB10.PtrueDecodeMemory
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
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
set_option maxHeartbeats 1800000
/-- Only the load or store patterns can alter memory beyond the instruction
fetch translation update in a cycle returning to user mode. -/
theorem gb10_sve_pattern_memory {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    ∃ pa u, Translate.okResult (Translate.translate c (Translate.memOf s) fetchAccess s.regs._PC) =
      some (pa,u) ∧
      (final.mem ≠ Translate.applyUpdate c.ee s.mem u →
        p.key = ld1bBrKey ∨ p.key = ld1bBiKey ∨ p.key = st1bBrKey ∨ p.key = st1bBiKey) := by
  obtain ⟨_,_,_,sX,reach,_,t,_,dec,_,_,_,_,_,_,last,_⟩ :=
    gb10_sve_pattern_frame H matched aligned view p hp hit ok user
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
    exact False.elim (changed (gb10_whilelo_decode_memory q sX sel ready phase latch mt inv t dec))
  · have ready := sve_fetch_ready cntb (by decide +kernel) rfl H reach
    exact False.elim (changed (gb10_cntb_decode_memory q sX sel ready phase latch mt inv t dec))
  · have ready := sve_fetch_ready dup (by decide +kernel) rfl H reach
    exact False.elim (changed (gb10_dup_decode_memory q sX sel ready phase latch mt inv t dec))
  · have ready := sve_fetch_ready ptrue (by decide +kernel) rfl H reach
    exact False.elim (changed (gb10_ptrue_decode_memory q sX sel ready phase latch mt inv t dec))
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr rfl))

end IsaWitness.Chip.GB10
end
