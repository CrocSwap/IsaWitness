/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiActiveFaultRelease
public import IsaWitness.Chip.GB10.St1bBiIdleRelease
public import IsaWitness.Chip.GB10.SveSelectedWord

public import IsaWitness.Chip.GB10.St1bInactiveWalk
import IsaWitness.Std.Forms.Sve.St1bBi.Access
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import IsaWitness.Std.Forms.Sve.St1bBi.Binding
import IsaWitness.Std.Forms.Sve.St1bBi.Decode
import IsaWitness.Chip.GB10.SveEmptyMask
import IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Base.Run.Defs
import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.St1bBi IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 14000

open IsaWitness.Std.RegistryV2 IsaWitness.Std.SimdLength IsaWitness.Std.Forms.Sve.Bytes

theorem gb10_st1bBi_inactive_release {real : Type} [SailReal real] (q : Query) (x : Fields) (s : State)
    (sel : (decoder Empty).select q = some st1bBiKey) (eq : encode x = q.word) (ready : Ready st1bBi s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (guard : Mask.anyActive (pValue (pg x) (Sail.Int.toNatChecked
      (Int.ediv (lengthAt s.regs).toNat 8)) s.regs) (width x) = false ∨
      (x.rn.toNat = 31 ∧ LdstKit.spBad s.regs = true)) :
    (⟨st1bBiKey,st1bBi⟩ : Pattern model).active q.word q.floor ∧
    (∃ e, lookup inventory st1bBiKey = some e ∧ WordResult e q.word s) ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) s ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 q.word) s := by
  obtain ⟨active, result⟩ := sve_selected_word q st1bBi
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))) sel ready
  refine ⟨active, result, ?_⟩
  rw [← eq]
  by_cases off : Mask.anyActive (pValue (pg x) (Sail.Int.toNatChecked
      (Int.ediv (lengthAt s.regs).toNat 8)) s.regs) (width x) = false
  · constructor
    · apply gb10_st1bBi_outcome x s ready phase latch matched
      intro t hr live
      let vl := (SimdLength.lengthAt s.regs).toNat
      obtain ⟨u,acc,b,init,regs,cut⟩ := St1bBiRegistry.finish_run vl x t (pValue (pg x) _ s.regs)
        (by rw [hr]; exact rfl)
      have mt : MatchesChipFull gb10 u.regs := by rw [regs,hr]; exact matched
      have phaseU := Decode.cycleExecReady_sameRegs regs live
      rw [off] at cut
      apply decoderOutcome_of_eq cut
      apply sve_idle_outcome _ _ _ _ phaseU mt
      intro v _ readyV
      rw [transfer,lanes,sve_inactive_store _ _ _ _ _ (width_valid x) off]
      exact cycleDecodeOutcome_of_ok rfl readyV
    · apply gb10_sve_fault_release st1bBi (encode x) s ready phase latch matched
        (k := finish x) (invalid := false) (binding x) (decode_eq x)
      intro _ t hr live
      let vl := (SimdLength.lengthAt s.regs).toNat
      obtain ⟨u,acc,b,init,regs,cut⟩ := St1bBiRegistry.finish_run vl x t (pValue (pg x) _ s.regs)
        (by rw [hr]; exact rfl)
      have mt : MatchesChipFull gb10 u.regs := by rw [regs,hr]; exact matched
      have phaseU := Decode.cycleExecReady_sameRegs regs live
      rw [off] at cut
      apply CntdTerminal.transfer regs cut
      apply sve_idle_terminal _ _ _ _ phaseU mt
      intro v _ readyV
      rw [transfer,lanes,sve_inactive_store _ _ _ _ _ (width_valid x) off]
      exact ⟨⟨noME_of_ok rfl,trivial⟩,fun h => h⟩
  · obtain ⟨sp, bad⟩ := guard.resolve_left off
    exact gb10_st1bBi_active_fault_release x s ready phase latch matched sp bad
      (by simpa using off)

end IsaWitness.Chip.GB10
end
