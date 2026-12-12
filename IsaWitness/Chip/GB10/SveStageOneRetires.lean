/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStageOneUser
public import IsaWitness.Chip.GB10.CntbHandlerLevel
public import IsaWitness.Chip.GB10.WhileloHandlerLevel
public import IsaWitness.Chip.GB10.Ld1bBiHandlerLevel
public import IsaWitness.Chip.GB10.St1bBiHandlerLevel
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

private theorem stageKeys {pc : Nat} {w : BitVec 32} {k : Key model}
    (h : (pc,w,k) ∈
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
       (0xa1cac,0xe401e401#32,st1bBiKey)]) :
    k = cntbKey ∨ k = whileloKey ∨ (k = ld1bBiKey ∨ k = st1bBiKey) ∧
    (w.extractLsb' 5 5).toNat ≠ 31 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩

  all_goals first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr ⟨.inl rfl,by decide +kernel⟩) | exact .inr (.inr ⟨.inr rfl,by decide +kernel⟩)

/-- Any stage 1 libc cycle returning to EL0 retired the instruction at the
observed PC, including its PMU event and epilogue. -/
theorem gb10_sve_stage_one_retires {real : Type} [SailReal real]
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
      (∃ t u, (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .ok () t ∧
        PMUEvent PMU_EVENT_INST_RETIRED t = .ok () u ∧ userEnd u = .ok () final) := by
  obtain ⟨obs,drawn,sF,sX,reach,result,paths⟩ :=
    gb10_sve_stage_one_user H matched aligned view h ok user
  refine ⟨obs,drawn,sF,sX,reach,result,?_⟩
  rcases paths with hRet | ⟨ex,t,hRan,hTaken,hEL,_⟩
  · exact hRet
  exfalso
  obtain ⟨q,eq,_,sel,_⟩ := SveLibc.selected_at h
  have keys := stageKeys h
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  have latch := inv.1.1.2.1.2
  have mt := sve_fetch_match H reach matched
  rw [← eq] at hRan
  rcases keys with rfl | rfl | ⟨rfl | rfl,hBase⟩
  · have ready := sve_fetch_ready cntb (by decide +kernel) (by decide +kernel) H reach
    exact gb10_cntb_handler_level q sX sel ready phase latch mt inv ex t hRan hTaken hEL
  · have ready := sve_fetch_ready whilelo (by decide +kernel) (by decide +kernel) H reach
    exact gb10_whilelo_handler_level q sX sel ready phase latch mt inv ex t hRan hTaken hEL
  · rw [← eq] at hBase
    have ready := sve_fetch_ready ld1bBi (by decide +kernel) (by decide +kernel) H reach
    exact gb10_ld1bBi_handler_level q sX sel ready phase latch mt ram access inv ex t hRan hTaken hBase hEL
  · rw [← eq] at hBase
    have ready := sve_fetch_ready st1bBi (by decide +kernel) (by decide +kernel) H reach
    exact gb10_st1bBi_handler_level q sX sel ready phase latch mt ram access inv ex t hRan hTaken hBase hEL

end IsaWitness.Chip.GB10
end
