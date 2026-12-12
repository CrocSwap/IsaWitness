/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.PtrueHitRelease
public import IsaWitness.Chip.GB10.SveSelectedWord

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Ptrue IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false

open IsaWitness.Std.RegistryV2

theorem gb10_ptrue_selected_release {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some ptrueKey) (ready : Ready ptrue s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    (⟨ptrueKey,ptrue⟩ : Pattern model).active q.word q.floor ∧
    (∃ e, lookup inventory ptrueKey = some e ∧ WordResult e q.word s) ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) s ∧
    NoME (__DecodeExecute (real := real) .__A64 q.word) s ∧
    KeepsBtt (__DecodeExecute (real := real) .__A64 q.word) s := by
  obtain ⟨active, result⟩ := sve_selected_word q ptrue
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) sel ready
  exact ⟨active, result, gb10_ptrue_hit_release _ _ active.2 ready phase latch matched⟩

end IsaWitness.Chip.GB10
end
