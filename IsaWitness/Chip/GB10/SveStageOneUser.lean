/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStageOneCycle
public import IsaWitness.Chip.GB10.SveUndefinedLevel
public import IsaWitness.Chip.GB10.SvePollReceipt
import all IsaWitness.Chip.GB10.SveRetireOrTaken
import all IsaWitness.Std.UserView.Cycle.Internal.CycleEpilogueLevel
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

/-- A cycle ending in user mode neither took a pending interrupt nor
entered the undefined handler. A decoder exception would have to finish
at EL0 already, before the epilogue. -/
theorem gb10_sve_stage_one_user {real : Type} [SailReal real]
    {base : Nat} {k : Key model} {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (h : (s.regs._PC.toNat - base,w,k) ∈
      [(0xa1b8c,0x0420e3e6#32,cntbKey),
       (0xa1b98,0x25221fe0#32,whileloKey),
       (0xa1b9c,0x25221cc1#32,whileloKey),
       (0xa1ba0,0xa400a020#32,ld1bBiKey),
       (0xa1ba4,0xa401a421#32,ld1bBiKey),
       (0xa1ba8,0xe400e000#32,st1bBiKey),
       (0xa1bac,0xe401e401#32,st1bBiKey),
       (0xa1c8c,0x0420e3e6#32,cntbKey),
       (0xa1c98,0x25221fe0#32,whileloKey),
       (0xa1c9c,0x25221cc1#32,whileloKey),
       (0xa1ca0,0xa400a020#32,ld1bBiKey),
       (0xa1ca4,0xa401a421#32,ld1bBiKey),
       (0xa1ca8,0xe400e000#32,st1bBiKey),
       (0xa1cac,0xe401e401#32,st1bBiKey)])
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    cycleA64Word s = some w ∧ ∃ drawn sF sX, ReachExec s sF sX drawn w ∧
      (∃ e, lookup inventory k = some e ∧ WordResult e w sX) ∧
      ((∃ t u, (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .ok () t ∧
        PMUEvent PMU_EVENT_INST_RETIRED t = .ok () u ∧ userEnd u = .ok () final) ∨
       (∃ ex t, (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) t ∧
         IsExceptionTaken ex = true ∧ t.regs.PSTATE.EL = EL0 ∧ userEnd t = .ok () final)) := by
  obtain ⟨z,actual,paths⟩ := gb10_sve_stage_one_cycle (real := real) H matched aligned view h
  rw [ok] at actual
  cases actual
  rcases paths with ⟨req,_,taken⟩ | ⟨obs,drawn,sF,sX,reach,result,outcome⟩
  · obtain ⟨el,_,_,_,_,_,levels,target,_⟩ := gb10_sve_poll_receipt H matched taken
    rw [target] at user
    rcases levels with rfl | rfl | rfl <;> exact absurd user (by decide)
  refine ⟨obs,drawn,sF,sX,reach,result,?_⟩
  rcases outcome with hRetired | ⟨ex,t,hRan,hBranch⟩
  · exact .inl hRetired
  rcases hBranch with hTaken | hUndef
  · obtain ⟨hEx,hEnd⟩ := hTaken
    have level := userEnd_preservesEL t
    rw [hEnd] at level
    exact .inr ⟨ex,t,hRan,hEx,level.symm.trans user,hEnd⟩
  · obtain ⟨rfl,hEntry⟩ := hUndef
    obtain ⟨q,eq,_⟩ := SveLibc.selected_at h
    have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
    exact False.elim (gb10_sve_undefined_level H reach mem q eq matched hRan hEntry user)

end IsaWitness.Chip.GB10
end
