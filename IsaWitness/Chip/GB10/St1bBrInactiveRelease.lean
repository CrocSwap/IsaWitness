/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBrGuardRelease
import all IsaWitness.Chip.GB10.St1bBrIdleOutcome
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import IsaWitness.Std.Forms.Sve.St1bBr.Access
import IsaWitness.Std.Forms.Sve.St1bBr.Decode
import IsaWitness.Chip.GB10.St1bInactiveWalk
import all IsaWitness.Std.UserView.Decode.Forms.Internal.EodProgramNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
public import IsaWitness.Chip.GB10.St1bBrIdleRelease
public import IsaWitness.Chip.GB10.St1bBrActiveFaultRelease
public import IsaWitness.Chip.GB10.SveSelectedWord

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Forms.Sve.St1bBr Forms.Sve.Bytes RegistryV2.Sve SimdLength
set_option autoImplicit false

open RegistryV2

open Forms.Sve

private theorem inactive_finish (x : Fields) (vl : Nat) (s : State)
    (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs)
    (inactive : Mask.anyActive (pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs)
      (width x) = false) :
    DecoderOutcome (finish x vl).run s ∧ CntdTerminal (finish x vl).run s := by
  obtain ⟨a,init,acc,v,fetch,ar,eq⟩ := to_base x s vl
  rw [inactive, transfer, lanes, sve_inactive_store _ _ _ _ _ (width_valid x) inactive] at eq
  have mt : MatchesChipFull gb10 a.regs := ar.symm ▸ matched
  have ph := Decode.cycleExecReady_sameRegs ar phase
  constructor
  · apply decoderOutcome_of_eq eq
    exact sve_idle_outcome _ _ _ a ph mt fun u _ h => cycleDecodeOutcome_of_ok (t := u) rfl h
  · apply CntdTerminal.transfer ar eq
    exact sve_idle_terminal _ _ _ a ph mt fun u _ _ => ⟨⟨noME_of_ok (t := u) rfl,trivial⟩,fun h => h⟩

theorem gb10_st1bBr_inactive_release {real : Type} [SailReal real] (q : Query) (x : Fields) (s : State)
    (eq : encode x = q.word) (sel : (decoder Empty).select q = some st1bBrKey)
    (ready : Ready st1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (guard : let mask := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8)) s.regs
             x.rm = 31#5 ∨ Mask.anyActive mask (width x) = false ∨
               (x.rn.toNat = 31 ∧ LdstKit.spBad s.regs = true)) :
    (⟨st1bBrKey,st1bBr⟩ : Pattern model).active q.word q.floor ∧
    (∃ e, lookup inventory st1bBrKey = some e ∧ WordResult e q.word s) ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) s ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 q.word) s := by
  by_cases off : Mask.anyActive (pValue (pg x) (Sail.Int.toNatChecked
    (Int.ediv (lengthAt s.regs).toNat 8)) s.regs) (width x) = false
  · obtain ⟨active,result⟩ := sve_selected_word q st1bBr (by simp [patterns]) sel ready
    refine ⟨active,result,?_⟩
    rw [← eq]
    have finishAt (t : State) (regs : t.regs = Register.SEE.set st1bBr.seeIndex s.regs)
        (ph : CycleExecReady t) := inactive_finish x (lengthAt s.regs).toNat t ph
      (by rw [regs]; exact matched) (by rw [regs]; exact off)
    exact ⟨gb10_st1bBr_outcome x s ready phase latch matched (fun _ t r h => (finishAt t r h).1),
      gb10_sve_fault_release st1bBr (encode x) s ready phase latch matched (k := finish x)
        (invalid := x.rm == 31#5) (binding x) (decode_eq x) (fun _ t r h => (finishAt t r h).2)⟩
  apply gb10_st1bBr_guard_release q x s eq sel ready phase latch matched
  rcases guard with bad | empty | ⟨sp, fail⟩
  · exact .inl bad
  · exact False.elim (off empty)
  · exact .inr (.inr ⟨sp,fail,by simpa using off⟩)

end IsaWitness.Chip.GB10
end
