/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.DupHitRelease
public import IsaWitness.Chip.GB10.SveSelectedWord

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Dup IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false

open IsaWitness.Std.RegistryV2

theorem gb10_dup_selected_release {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some dupKey) (ready : Ready dup s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    (⟨dupKey,dup⟩ : Pattern model).active q.word q.floor ∧
    (∃ e, lookup inventory dupKey = some e ∧ WordResult e q.word s) ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) s ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 q.word) s := by
  obtain ⟨active, result⟩ := sve_selected_word q dup
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) sel ready
  exact ⟨active, result, gb10_dup_hit_release _ _ active.2 ready phase latch matched⟩

end IsaWitness.Chip.GB10
end
