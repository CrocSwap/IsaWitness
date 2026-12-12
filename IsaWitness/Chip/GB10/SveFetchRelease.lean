/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveAllRelease
public import IsaWitness.Chip.GB10.SveRegistryFetchReady
public import IsaWitness.Chip.GB10.SveFetchMatch
public import IsaWitness.Chip.GB10.SveFetchFrame
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false

/-- A real fetched word admitted by the eight-row decoder needs no
classification in the legacy inventory and no assumed decoder postcondition. -/
theorem gb10_sve_fetch_release {real : Type} [SailReal real]
    {s sF sX : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn w)
    (mem : Mem.Store.MemPremises s) (q : Query) (eq : q.word = w)
    (matched : MatchesChipFull gb10 s.regs) :
    (∃ k, (decoder Empty).select q = some k ∧
      ∃ e, lookup inventory k = some e ∧ WordResult e w sX) ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 w) sX ∧
    NoME (__DecodeExecute (real := real) .__A64 w) sX ∧
    KeepsBtt (__DecodeExecute (real := real) .__A64 w) sX := by
  subst w
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  obtain ⟨p,inList,active⟩ := q.admitted
  have bounds : 0 ≤ p.descriptor.seeIndex ∧ p.descriptor.seeFloor = none := by
    simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have ready := sve_fetch_ready p.descriptor bounds.1 bounds.2 H reach
  exact gb10_sve_all_release q sX ⟨p,inList,active,ready,fun _ => ⟨ram,access,inv⟩⟩
    phase inv.1.1.2.1.2 (sve_fetch_match H reach matched)

end IsaWitness.Chip.GB10
end
