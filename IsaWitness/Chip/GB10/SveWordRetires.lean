/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBrHandlerLevel
public import IsaWitness.Chip.GB10.St1bBrHandlerLevel
public import IsaWitness.Chip.GB10.DupHandlerLevel
public import IsaWitness.Chip.GB10.PtrueHandlerLevel
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
public import IsaWitness.Chip.GB10.SveWordUser
public import IsaWitness.Chip.GB10.CntbHandlerLevel
public import IsaWitness.Chip.GB10.WhileloHandlerLevel
public import IsaWitness.Chip.GB10.Ld1bBiAnyLevel
public import IsaWitness.Chip.GB10.St1bBiAnyLevel
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

theorem gb10_sve_word_retires {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    cycleA64Word s = some w ∧ ∃ drawn sF sX, ReachExec s sF sX drawn w ∧
      (∃ e, lookup inventory p.key = some e ∧ WordResult e w sX) ∧
      (∃ t u, (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .ok () t ∧
        PMUEvent PMU_EVENT_INST_RETIRED t = .ok () u ∧ userEnd u = .ok () final) := by
  obtain ⟨obs,drawn,sF,sX,reach,result,paths⟩ :=
    gb10_sve_word_user H matched aligned view p hp hit ok user
  refine ⟨obs,drawn,sF,sX,reach,result,?_⟩
  rcases paths with hRet | ⟨ex,t,hRan,hTaken,hEL,_⟩
  · exact hRet
  exfalso
  obtain ⟨q,eq,_,sel,_⟩ := sve_fetch_query w p hp hit
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  have latch := inv.1.1.2.1.2
  have mt := sve_fetch_match H reach matched
  rw [← eq] at hRan
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have ready := sve_fetch_ready whilelo (by decide +kernel) rfl H reach
    exact gb10_whilelo_handler_level q sX sel ready phase latch mt inv ex t hRan hTaken hEL
  · have ready := sve_fetch_ready cntb (by decide +kernel) rfl H reach
    exact gb10_cntb_handler_level q sX sel ready phase latch mt inv ex t hRan hTaken hEL
  · have ready := sve_fetch_ready dup (by decide +kernel) rfl H reach
    exact gb10_dup_handler_level q sX sel ready phase latch mt inv ex t hRan hTaken hEL
  · have ready := sve_fetch_ready ptrue (by decide +kernel) rfl H reach
    exact gb10_ptrue_handler_level q sX sel ready phase latch mt inv ex t hRan hTaken hEL
  · have ready := sve_fetch_ready ld1bBr (by decide +kernel) rfl H reach
    exact gb10_ld1bBr_handler_level q sX sel ready phase latch mt ram access inv ex t hRan hTaken hEL
  · have ready := sve_fetch_ready ld1bBi (by decide +kernel) rfl H reach
    exact gb10_ld1bBi_any_level q sX sel ready phase latch mt ram access inv ex t hRan hTaken hEL
  · have ready := sve_fetch_ready st1bBr (by decide +kernel) rfl H reach
    exact gb10_st1bBr_handler_level q sX sel ready phase latch mt ram access inv ex t hRan hTaken hEL
  · have ready := sve_fetch_ready st1bBi (by decide +kernel) rfl H reach
    exact gb10_st1bBi_any_level q sX sel ready phase latch mt ram access inv ex t hRan hTaken hEL

end IsaWitness.Chip.GB10
end
