/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiEmptyRelease
public import IsaWitness.Chip.GB10.St1bBiEmptyLength
public import IsaWitness.Chip.GB10.St1bBiEmptyAligned
public import IsaWitness.Chip.GB10.SveSelectedWord

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.St1bBi IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false

open IsaWitness.Std.RegistryV2 IsaWitness.Std.SimdLength IsaWitness.Std.Forms.Sve.Bytes

theorem gb10_st1bBi_selected_release {real : Type} [SailReal real] (q : Query) (x : Fields) (s : State)
    (sel : (decoder Empty).select q = some st1bBiKey) (eq : encode x = q.word) (ready : Ready st1bBi s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (safe : x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false)
    (mask : pValue (pg x) (St1bBiRegistry.predicateSize (lengthAt s.regs).toNat) s.regs = 0) :
    (⟨st1bBiKey,st1bBi⟩ : Pattern model).active q.word q.floor ∧
    (∃ e, lookup inventory st1bBiKey = some e ∧ WordResult e q.word s) ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) s ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 q.word) s := by
  obtain ⟨active, result⟩ := sve_selected_word q st1bBi
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))) sel ready
  refine ⟨active, result, ?_⟩
  rw [← eq]
  refine ⟨?_, gb10_st1bBi_empty_release x s ready phase latch matched safe mask⟩
  rcases safe with h | h
  · exact gb10_st1bBi_empty_length x s ready phase latch matched h mask
  · exact gb10_st1bBi_empty_aligned x s ready phase latch matched h mask

end IsaWitness.Chip.GB10
end
