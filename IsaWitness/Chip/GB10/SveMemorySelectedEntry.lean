/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBrSelectedEntry
public import IsaWitness.Chip.GB10.Ld1bBiSelectedEntry
public import IsaWitness.Chip.GB10.St1bBrSelectedEntry
public import IsaWitness.Chip.GB10.St1bBiSelectedEntry

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 14000

/-- A ready memory-pattern query determines its key by decoder selection.
The inventory result and full A64 execution refer to the same word and state. -/
theorem gb10_sve_memory_selected_entry {real : Type} [SailReal real] (q : Query) (s : State)
    (rows : ∃ p ∈ ([⟨ld1bBrKey,ld1bBr⟩, ⟨ld1bBiKey,ld1bBi⟩, ⟨st1bBrKey,st1bBr⟩, ⟨st1bBiKey,st1bBi⟩] :
      List (Pattern model)), p.active q.word q.floor ∧ Ready p.descriptor s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : Cycle.DataMemoryBacked s) (memory : Mem.Store.MemPremises s) (inv : Cycle.Proof.ExecInvW [] s s) :
    (∃ k, (decoder Empty).select q = some k ∧
      ∃ e, lookup inventory k = some e ∧ WordResult e q.word s) ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) s ∧
    NoME (__DecodeExecute (real := real) .__A64 q.word) s ∧
    KeepsBtt (__DecodeExecute (real := real) .__A64 q.word) s := by
  obtain ⟨p, mem, active, ready⟩ := rows
  have all : p ∈ patterns := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> simp only [patterns, List.mem_cons, true_or, or_true]
  have sel : (decoder Empty).select q = some p.key := pattern_first masks_separated all active
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · obtain ⟨_, result, out, term⟩ :=
      gb10_ld1bBr_selected_entry (real := real) q s sel ready phase latch matched ram memory inv
    exact ⟨⟨_, sel, result⟩, out, term.1.1, term.2⟩
  · obtain ⟨_, result, out, term⟩ :=
      gb10_ld1bBi_selected_entry (real := real) q s sel ready phase latch matched ram memory inv
    exact ⟨⟨_, sel, result⟩, out, term.1.1, term.2⟩
  · obtain ⟨_, result, out, term⟩ :=
      gb10_st1bBr_selected_entry (real := real) q s sel ready phase latch matched ram memory inv
    exact ⟨⟨_, sel, result⟩, out, term.1.1, term.2⟩
  · obtain ⟨_, result, out, term⟩ :=
      gb10_st1bBi_selected_entry (real := real) q s sel ready phase latch matched ram memory inv
    exact ⟨⟨_, sel, result⟩, out, term.1.1, term.2⟩

end IsaWitness.Chip.GB10
end
