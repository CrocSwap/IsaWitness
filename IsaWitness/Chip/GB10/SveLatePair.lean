/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.SveLatePairFrame
import all IsaWitness.Chip.GB10.St1bLateTaken
public import IsaWitness.Chip.GB10.St1bPartialExit
import all IsaWitness.Chip.GB10.SveWordIff
import all IsaWitness.Chip.GB10.Ld1bLateTaken
public import IsaWitness.Chip.GB10.Ld1bLateExit
import all IsaWitness.Chip.GB10.SveLateReady
import all IsaWitness.Chip.GB10.SveWordImage
import all IsaWitness.Chip.GB10.SveLateImage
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

/-- Two sparse byte operations start with identical registers and memory
differing only at instruction bytes one and three. The store commits one
additional byte, while the load leaves its input memory intact. -/
theorem gb10_sve_late_pair {real : Type} [SailReal real] :
    ∃ (r w rEnd wEnd : State) (c : Translate.Cfg) (acc : AccessDescriptor),
      SveFetchHyp r c acc ∧ SveFetchHyp w c acc ∧ MatchesChipFull gb10 r.regs ∧
      r.regs = w.regs ∧ r.regs._PC = 0#64 ∧
      (∀ x, r.mem.get? x ≠ w.mem.get? x ↔ x = 0x20001 ∨ x = 0x20003) ∧
      cycleA64Word r = some 0xa400a000#32 ∧ cycleA64Word w = some 0xe400e000#32 ∧
      (__TopLevel (real := real) () : SailM Unit) r = .ok () rEnd ∧
      (__TopLevel (real := real) () : SailM Unit) w = .ok () wEnd ∧
      rEnd.regs.PSTATE.EL ≠ EL0 ∧ (wEnd.regs.PSTATE.EL = EL1 ∨ wEnd.regs.PSTATE.EL = EL2) ∧
      rEnd.mem = r.mem ∧ wEnd.mem = w.mem.insert 0x20ffe 0xab#8 ∧
      (∀ x, rEnd.mem.get? x ≠ wEnd.mem.get? x ↔ x = 0x20001 ∨ x = 0x20003 ∨ x = 0x20ffe) := by
  obtain ⟨r,_,_,_,hr,_,mr,vr,rr,pr,sr,ir,ar⟩ := SveLateExample.ready_pair 0xa400a000#32 (.inr rfl)
  obtain ⟨w,_,_,_,hw,_,mw,vw,rw',pw,sw,iw,aw⟩ := SveLateExample.ready_pair 0xe400e000#32 (.inl rfl)
  have initial (x : Nat) : r.mem.get? x ≠ w.mem.get? x ↔ x = 0x20001 ∨ x = 0x20003 := by
    rw [ar,aw]
    exact SveWordExample.late_pair_frame x
  obtain ⟨zr,kept,fault⟩ := ld1b_late_taken hr rr mr ir (sr.trans ar)
  have dec := fault real
  obtain ⟨obsR,_,rEnd,okR,_,lastR,_⟩ := gb10_ld1bBi_late_exit hr rr mr dec
  have above : rEnd.regs.PSTATE.EL ≠ EL0 := by
    intro user
    let p : Pattern model := ⟨ld1bBiKey,ld1bBi⟩
    obtain ⟨_,_,_,_,other,_,_,_,retired,_⟩ :=
      (gb10_sve_word_iff hr mr (by rw [pr]; rfl) vr p (by simp [patterns,p]) (by decide +kernel) okR).1.mp user
    rw [← same_decode rr other,dec] at retired
    cases retired
  obtain ⟨zw,bad,_,_,orig,put,_⟩ := st1b_late_taken (real := real) hw rw' iw mw pw vw sw aw
  rw [← sw] at orig put
  obtain ⟨obsW,wEnd,okW,_,lastW,updated,_,level,_⟩ :=
    gb10_st1b_partial_exit hw mw rw' bad orig put (by decide)
  rw [sw] at orig lastW
  have eq := lastR.trans (kept.trans sr)
  refine ⟨r,w,rEnd,wEnd,_,_,hr,hw,mr,ir.trans iw.symm,pr,initial,obsR,obsW,okR,okW,above,level,eq,lastW,?_⟩
  intro x
  rw [eq]
  by_cases hit : x = 0x20ffe
  · subst x
    have same : r.mem.get? 0x20ffe = w.mem.get? 0x20ffe :=
      Classical.byContradiction fun h => (by decide : ¬ (0x20ffe = (0x20001 : Nat) ∨ 0x20ffe = (0x20003 : Nat))) ((initial _).mp h)
    rw [same,orig,updated]
    decide
  rw [lastW,Std.ExtHashMap.get?_eq_getElem? (m := w.mem.insert _ _),
    Std.ExtHashMap.getElem?_insert,ite_eq_right (by simpa using Ne.symm hit),← Std.ExtHashMap.get?_eq_getElem?]
  simp only [initial,hit,or_false]

end IsaWitness.Chip.GB10
end
