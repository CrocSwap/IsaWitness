/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMemoryHandler
public import IsaWitness.Chip.GB10.SveRegisterHandler
public import IsaWitness.Chip.GB10.SveTopRelease
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false

/-- The handler route for every fetched SVE word preserves the controls
needed by synchronous entry whenever the decoder requests that route. -/
theorem gb10_sve_fetch_handler {real : Type} [SailReal real]
    {s sF sX : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn w)
    (mem : Mem.Store.MemPremises s) (q : Query) (eq : q.word = w)
    (matched : MatchesChipFull gb10 s.regs)
    (ex : exception) (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z)
    (kind : (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true) :
    CycleSynchronousEntryConfig z.regs ∧ KernelMaintainedCfg z.regs := by
  subst w
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  obtain ⟨p,inList,active⟩ := q.admitted
  have bounds : 0 ≤ p.descriptor.seeIndex ∧ p.descriptor.seeFloor = none := by
    simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have ready := sve_fetch_ready p.descriptor bounds.1 bounds.2 H reach
  have latch := inv.1.1.2.1.2
  have mt := sve_fetch_match H reach matched
  change p ∈ ([⟨whileloKey,whilelo⟩, ⟨cntbKey,cntb⟩, ⟨dupKey,dup⟩, ⟨ptrueKey,ptrue⟩] ++
    [⟨ld1bBrKey,ld1bBr⟩, ⟨ld1bBiKey,ld1bBi⟩, ⟨st1bBrKey,st1bBr⟩, ⟨st1bBiKey,st1bBi⟩] :
      List (Pattern model)) at inList
  rcases List.mem_append.mp inList with reg | data
  · exact gb10_sve_register_handler q sX ⟨p,reg,active,ready⟩ phase latch mt inv ex z ran kind
  · exact gb10_sve_memory_handler q sX ⟨p,data,active,ready⟩ phase latch mt ram access inv ex z ran kind

/-- From successful fetch and memory premises to top-level model-error
exclusion. Selection, inventory and execution all concern the fetched word. -/
theorem gb10_sve_top_complete {real : Type} [SailReal real]
    {s sF sX : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn w)
    (mem : Mem.Store.MemPremises s) (q : Query) (eq : q.word = w)
    (matched : MatchesChipFull gb10 s.regs) :
    (∃ k, (decoder Empty).select q = some k ∧
      ∃ e, lookup inventory k = some e ∧ WordResult e w sX) ∧
    NoME (__TopLevel (real := real) ()) s :=
  gb10_sve_top_release H reach mem q eq matched
    (gb10_sve_fetch_handler (real := real) H reach mem q eq matched)

end IsaWitness.Chip.GB10
end
