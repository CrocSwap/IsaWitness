/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
public import IsaWitness.Chip.GB10.SveFetchMatch
public import IsaWitness.Chip.GB10.SveScalarEvents
public import IsaWitness.Chip.GB10.DupEvents
public import IsaWitness.Chip.GB10.SveCountErrorEvents
public import IsaWitness.Chip.GB10.DupErrorEvents
public import IsaWitness.Chip.GB10.PtrueErrorEvents
public import IsaWitness.Chip.GB10.SveCycleEvents
import all IsaWitness.Std.Cycle.OutcomeDefs
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000

/-- Only byte loads and stores can contribute data addresses. -/
theorem sve_register_events {real : Type} [SailReal real]
    {w : BitVec 32} {s sF sX : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s sF sX drawn w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (nonempty : dataVATraceV3 (eventDelta sX
      (resultState (__DecodeExecute (real := real) .__A64 w sX))) ≠ []) :
    p.key = ld1bBrKey ∨ p.key = ld1bBiKey ∨ p.key = st1bBrKey ∨ p.key = st1bBiKey := by
  obtain ⟨q,eq,_,sel,_⟩ := sve_fetch_query w p hp hit
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,_,_,inv⟩ := sve_fetch_frame H reach mem
  have latch := inv.1.1.2.1.2
  have mt := sve_fetch_match H reach matched
  obtain ⟨_,_,path⟩ := gb10_sve_top_outcome (real := real) H reach mem q eq matched
  rw [← eq] at nonempty path
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have ready := sve_fetch_ready whilelo (by decide +kernel) rfl H reach
    exfalso
    apply nonempty
    rcases path with ⟨z,_,dec,_⟩ | ⟨_,z,dec,_⟩ <;> rw [dec]
    · exact (gb10_whilelo_events q sX sel ready phase latch mt inv z dec).2
    · exact gb10_whilelo_access_quiet q sX sel ready phase latch mt inv z dec
  · have ready := sve_fetch_ready cntb (by decide +kernel) rfl H reach
    exfalso
    apply nonempty
    rcases path with ⟨z,_,dec,_⟩ | ⟨_,z,dec,_⟩ <;> rw [dec]
    · exact (gb10_cntb_events q sX sel ready phase latch mt inv z dec).2
    · exact gb10_cntb_access_quiet q sX sel ready phase latch mt z dec
  · have ready := sve_fetch_ready dup (by decide +kernel) rfl H reach
    exfalso
    apply nonempty
    rcases path with ⟨z,_,dec,_⟩ | ⟨_,z,dec,_⟩ <;> rw [dec]
    · exact (gb10_dup_events q sX sel ready phase latch mt inv z dec).2
    · exact gb10_dup_error_quiet q sX sel ready phase latch mt inv z dec
  · have ready := sve_fetch_ready ptrue (by decide +kernel) rfl H reach
    exfalso
    apply nonempty
    rcases path with ⟨z,_,dec,_⟩ | ⟨_,z,dec,_⟩ <;> rw [dec]
    · exact (gb10_ptrue_events q sX sel ready phase latch mt inv z dec).2
    · exact gb10_ptrue_access_quiet q sX sel ready phase latch mt inv z dec
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr rfl))

end IsaWitness.Chip.GB10
end
