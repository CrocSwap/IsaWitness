/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTakenReady
import IsaWitness.Chip.GB10.CntbTakenBranch
import IsaWitness.Chip.GB10.WhileloTakenBranch
import IsaWitness.Chip.GB10.DupTakenBranch
import IsaWitness.Chip.GB10.PtrueTakenBranch
import IsaWitness.Chip.GB10.Ld1bBrTakenBranch
import IsaWitness.Chip.GB10.St1bBrTakenBranch
import IsaWitness.Chip.GB10.Ld1bBiAnyBranch
import IsaWitness.Chip.GB10.St1bBiAnyBranch
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000

theorem gb10_sve_pattern_branch {real : Type} [SailReal real]
    {w : BitVec 32}
    {s sF sX z : State} {drawn : __InstrEnc × BitVec 32} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s sF sX drawn w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (bad : (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
      .error (.User (.Error_ExceptionTaken ())) z) :
    z.regs.__BranchTaken = true := by
  obtain ⟨q,eq,_,sel,_⟩ := sve_fetch_query w p hp hit
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  have latch := inv.1.1.2.1.2
  have mt := sve_fetch_match H reach matched
  rw [← eq] at bad
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gb10_whilelo_taken_branch q sX sel (sve_fetch_ready whilelo (by decide +kernel) rfl H reach)
      phase latch mt z bad
  · exact gb10_cntb_taken_branch q sX sel (sve_fetch_ready cntb (by decide +kernel) rfl H reach)
      phase latch mt z bad
  · exact gb10_dup_taken_branch q sX sel (sve_fetch_ready dup (by decide +kernel) rfl H reach)
      phase latch mt z bad
  · exact gb10_ptrue_taken_branch q sX sel (sve_fetch_ready ptrue (by decide +kernel) rfl H reach)
      phase latch mt z bad
  · exact gb10_ld1bBr_taken_branch q sX sel (sve_fetch_ready ld1bBr (by decide +kernel) rfl H reach)
      phase latch mt ram access inv z bad
  · exact gb10_ld1bBi_any_branch q sX sel (sve_fetch_ready ld1bBi (by decide +kernel) rfl H reach)
      phase latch mt ram access inv z bad
  · exact gb10_st1bBr_taken_branch q sX sel (sve_fetch_ready st1bBr (by decide +kernel) rfl H reach)
      phase latch mt ram access inv z bad
  · exact gb10_st1bBi_any_branch q sX sel (sve_fetch_ready st1bBi (by decide +kernel) rfl H reach)
      phase latch mt ram access inv z bad

end IsaWitness.Chip.GB10
end
