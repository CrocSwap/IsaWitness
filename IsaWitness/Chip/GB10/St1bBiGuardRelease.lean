/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiActiveFaultRelease
public import IsaWitness.Chip.GB10.St1bBiIdleRelease
public import IsaWitness.Chip.GB10.SveSelectedWord

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.St1bBi IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false

open IsaWitness.Std.RegistryV2 IsaWitness.Std.SimdLength IsaWitness.Std.Forms.Sve.Bytes

theorem gb10_st1bBi_guard_release {real : Type} [SailReal real] (q : Query) (x : Fields) (s : State)
    (sel : (decoder Empty).select q = some st1bBiKey) (eq : encode x = q.word) (ready : Ready st1bBi s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (guard : pValue (pg x) (Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8)) s.regs = 0 ∨
      (x.rn.toNat = 31 ∧ LdstKit.spBad s.regs = true ∧
        Mask.anyActive (pValue (pg x) (Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8)) s.regs) (width x) = true)) :
    (⟨st1bBiKey,st1bBi⟩ : Pattern model).active q.word q.floor ∧
    (∃ e, lookup inventory st1bBiKey = some e ∧ WordResult e q.word s) ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) s ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 q.word) s := by
  obtain ⟨active, result⟩ := sve_selected_word q st1bBi
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))) sel ready
  refine ⟨active, result, ?_⟩
  rw [← eq]
  rcases guard with idle | ⟨sp, bad, activeMask⟩
  · exact gb10_st1bBi_idle_release x s ready phase latch matched idle
  · exact gb10_st1bBi_active_fault_release x s ready phase latch matched sp bad activeMask

end IsaWitness.Chip.GB10
end
