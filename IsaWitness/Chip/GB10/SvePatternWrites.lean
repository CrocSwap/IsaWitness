/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SvePatternFrame
public import IsaWitness.Chip.GB10.SveStageOneEntry
import IsaWitness.Chip.GB10.St1bBrVectorFrame
import IsaWitness.Chip.GB10.St1bBiStageOneIdle
import IsaWitness.Chip.GB10.DupStageOneFrame
import IsaWitness.Chip.GB10.PtrueStageOneFrame
import IsaWitness.Chip.GB10.Ld1bBrStageOneFrame
import IsaWitness.Chip.GB10.Ld1bBiStageOneFrame
import IsaWitness.Chip.GB10.St1bBrStageOneFrame
import IsaWitness.Chip.GB10.WhileloOtherDest
import IsaWitness.Chip.GB10.CntbOtherDest
import IsaWitness.Chip.GB10.PtrueOtherDest
import IsaWitness.Chip.GB10.DupOtherDest
import IsaWitness.Chip.GB10.Ld1bBiOtherDest
import IsaWitness.Chip.GB10.Ld1bBrOtherDest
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
/-- Any changed register in a user return is the encoded destination
and belongs to the register bank written by that pattern. -/
theorem gb10_sve_pattern_writes {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    (∀ i : Fin 31, final.regs.gpr[i.val] ≠ s.regs.gpr[i.val] →
      p.key = cntbKey ∧ i.val = (w.extractLsb' 0 5).toNat) ∧
    (∀ i : Fin 16, final.regs._P[i] ≠ s.regs._P[i] →
      (p.key = whileloKey ∨ p.key = ptrueKey) ∧ i.val = (w.extractLsb' 0 4).toNat) ∧
    (∀ i : Fin 32, final.regs._Z[i] ≠ s.regs._Z[i] →
      (p.key = dupKey ∨ p.key = ld1bBrKey ∨ p.key = ld1bBiKey) ∧
      i.val = (w.extractLsb' 0 5).toNat) := by
  obtain ⟨_,_,_,sX,reach,_,t,_,dec,_,_,_,fg,fp,fz,_⟩ :=
    gb10_sve_pattern_frame H matched aligned view p hp hit ok user
  obtain ⟨_,hg,hp',hz⟩ := sve_stage_one_entry H reach aligned view
  rw [fg,fp,fz,← hg,← hp',← hz]
  obtain ⟨q,eq,_,sel,_⟩ := sve_fetch_query w p hp hit
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  have latch := inv.1.1.2.1.2
  have mt := sve_fetch_match H reach matched
  rw [← eq] at dec ⊢
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have ready := sve_fetch_ready whilelo (by decide +kernel) rfl H reach
    obtain ⟨g,r,other⟩ := gb10_whilelo_other_dest q sX sel ready phase latch mt inv t dec
    rw [g,r]
    refine ⟨fun _ h => (h rfl).elim,?_,fun _ h => (h rfl).elim⟩
    intro i changed
    exact ⟨.inl rfl,Classical.byContradiction fun ne => changed (other i ne)⟩
  · have ready := sve_fetch_ready cntb (by decide +kernel) rfl H reach
    obtain ⟨g,r,other⟩ := gb10_cntb_other_dest q sX sel ready phase latch mt inv t dec
    rw [g,r]
    refine ⟨?_,fun _ h => (h rfl).elim,fun _ h => (h rfl).elim⟩
    intro i changed
    exact ⟨rfl,Classical.byContradiction fun ne => changed (other i ne)⟩
  · have ready := sve_fetch_ready dup (by decide +kernel) rfl H reach
    obtain ⟨g,r⟩ := gb10_dup_stage_one_frame q sX sel ready phase latch mt inv t dec
    have other := gb10_dup_other_dest q sX sel ready phase latch mt inv t dec
    rw [g,r]
    refine ⟨fun _ h => (h rfl).elim,fun _ h => (h rfl).elim,?_⟩
    intro i changed
    exact ⟨.inl rfl,Classical.byContradiction fun ne => changed (other i ne)⟩
  · have ready := sve_fetch_ready ptrue (by decide +kernel) rfl H reach
    obtain ⟨g,r⟩ := gb10_ptrue_stage_one_frame q sX sel ready phase latch mt inv t dec
    have other := gb10_ptrue_other_dest q sX sel ready phase latch mt inv t dec
    rw [g,r]
    refine ⟨fun _ h => (h rfl).elim,?_,fun _ h => (h rfl).elim⟩
    intro i changed
    exact ⟨.inr rfl,Classical.byContradiction fun ne => changed (other i ne)⟩
  · have ready := sve_fetch_ready ld1bBr (by decide +kernel) rfl H reach
    obtain ⟨g,r⟩ := gb10_ld1bBr_stage_one_frame q sX sel ready phase latch mt ram access inv t dec
    have other := gb10_ld1bBr_other_dest q sX sel ready phase latch mt ram access inv t dec
    rw [g,r]
    refine ⟨fun _ h => (h rfl).elim,fun _ h => (h rfl).elim,?_⟩
    intro i changed
    exact ⟨.inr (.inl rfl),Classical.byContradiction fun ne => changed (other i ne)⟩
  · have ready := sve_fetch_ready ld1bBi (by decide +kernel) rfl H reach
    obtain ⟨g,r⟩ := gb10_ld1bBi_stage_one_frame q sX sel ready phase latch mt ram access inv t dec
    have other := gb10_ld1bBi_other_dest q sX sel ready phase latch mt ram access inv t dec
    rw [g,r]
    refine ⟨fun _ h => (h rfl).elim,fun _ h => (h rfl).elim,?_⟩
    intro i changed
    exact ⟨.inr (.inr rfl),Classical.byContradiction fun ne => changed (other i ne)⟩
  · have ready := sve_fetch_ready st1bBr (by decide +kernel) rfl H reach
    obtain ⟨g,r⟩ := gb10_st1bBr_stage_one_frame q sX sel ready phase latch mt ram access inv t dec
    rw [g,r,gb10_st1bBr_vector_frame q sX sel ready phase latch mt ram access inv t dec]
    exact ⟨fun _ h => (h rfl).elim,fun _ h => (h rfl).elim,fun _ h => (h rfl).elim⟩
  · have ready := sve_fetch_ready st1bBi (by decide +kernel) rfl H reach
    rw [gb10_st1bBi_stage_one_frame q sX sel ready phase latch mt ram access inv t dec]
    exact ⟨fun _ h => (h rfl).elim,fun _ h => (h rfl).elim,fun _ h => (h rfl).elim⟩

end IsaWitness.Chip.GB10
end
