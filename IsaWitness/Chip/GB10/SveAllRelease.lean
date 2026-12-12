/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveRegisterRelease
public import IsaWitness.Chip.GB10.SveMemorySelectedEntry
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false

/-- A ready active row in the eight-form SVE registry yields the inventory
word result and full decoder outcome. Only memory rows require backing. -/
theorem gb10_sve_all_release {real : Type} [SailReal real] (q : Query) (s : State)
    (row : ∃ p ∈ patterns, p.active q.word q.floor ∧ Ready p.descriptor s ∧
      (p ∈ ([⟨ld1bBrKey,ld1bBr⟩, ⟨ld1bBiKey,ld1bBi⟩, ⟨st1bBrKey,st1bBr⟩, ⟨st1bBiKey,st1bBi⟩] :
        List (Pattern model)) → Cycle.DataMemoryBacked s ∧ Mem.Store.MemPremises s ∧ Cycle.Proof.ExecInvW [] s s))
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    (∃ k, (decoder Empty).select q = some k ∧
      ∃ e, lookup inventory k = some e ∧ WordResult e q.word s) ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) s ∧
    NoME (__DecodeExecute (real := real) .__A64 q.word) s ∧
    KeepsBtt (__DecodeExecute (real := real) .__A64 q.word) s := by
  obtain ⟨p,mem,active,ready,backing⟩ := row
  change p ∈ ([⟨whileloKey,whilelo⟩, ⟨cntbKey,cntb⟩, ⟨dupKey,dup⟩, ⟨ptrueKey,ptrue⟩] ++
    [⟨ld1bBrKey,ld1bBr⟩, ⟨ld1bBiKey,ld1bBi⟩, ⟨st1bBrKey,st1bBr⟩, ⟨st1bBiKey,st1bBi⟩] :
      List (Pattern model)) at mem
  rcases List.mem_append.mp mem with reg | data
  · exact gb10_sve_register_release q s ⟨p,reg,active,ready⟩ phase latch matched
  · obtain ⟨ram,access,inv⟩ := backing data
    exact gb10_sve_memory_selected_entry q s ⟨p,data,active,ready⟩ phase latch matched ram access inv

end IsaWitness.Chip.GB10
end
