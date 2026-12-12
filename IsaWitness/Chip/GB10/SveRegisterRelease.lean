/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.WhileloSelectedRelease
public import IsaWitness.Chip.GB10.CntbSelectedRelease
public import IsaWitness.Chip.GB10.DupSelectedRelease
public import IsaWitness.Chip.GB10.PtrueSelectedRelease

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 14000

/-- A ready register-pattern query determines its key by decoder selection.
The inventory result and full A64 execution refer to the same word and state. -/
theorem gb10_sve_register_release {real : Type} [SailReal real] (q : Query) (s : State)
    (reg : ∃ p ∈ ([⟨whileloKey,whilelo⟩, ⟨cntbKey,cntb⟩, ⟨dupKey,dup⟩, ⟨ptrueKey,ptrue⟩] :
      List (Pattern model)), p.active q.word q.floor ∧ Ready p.descriptor s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    (∃ k, (decoder Empty).select q = some k ∧
      ∃ e, lookup inventory k = some e ∧ WordResult e q.word s) ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) s ∧
    NoME (__DecodeExecute (real := real) .__A64 q.word) s ∧
    KeepsBtt (__DecodeExecute (real := real) .__A64 q.word) s := by
  obtain ⟨p, mem, active, ready⟩ := reg
  have all : p ∈ patterns := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> simp only [patterns, List.mem_cons, true_or, or_true]
  have sel : (decoder Empty).select q = some p.key := pattern_first masks_separated all active
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · obtain ⟨_, result, out, term⟩ :=
      gb10_whilelo_selected_release (real := real) q s sel ready phase latch matched
    exact ⟨⟨_, sel, result⟩, out, term.1.1, term.2⟩
  · obtain ⟨_, result, out, term⟩ :=
      gb10_cntb_selected_release (real := real) q s sel ready phase latch matched
    exact ⟨⟨_, sel, result⟩, out, term.1.1, term.2⟩
  · obtain ⟨_, result, out, term⟩ :=
      gb10_dup_selected_release (real := real) q s sel ready phase latch matched
    exact ⟨⟨_, sel, result⟩, out, term.1.1, term.2⟩
  · obtain ⟨_, result, out, clean, kept⟩ :=
      gb10_ptrue_selected_release (real := real) q s sel ready phase latch matched
    exact ⟨⟨_, sel, result⟩, out, clean, kept⟩

end IsaWitness.Chip.GB10
end
