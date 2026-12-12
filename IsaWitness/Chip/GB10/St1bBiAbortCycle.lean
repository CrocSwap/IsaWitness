/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStageOneIff
public import IsaWitness.Chip.GB10.SveObservedNone
public import IsaWitness.Chip.GB10.St1bBiAbortTrace
import all IsaWitness.Std.Cycle.OutcomeDefs
public import IsaWitness.Chip.GB10.St1bBiStageOneIdle
public import IsaWitness.Chip.GB10.SveStageOneEntry
public import IsaWitness.Chip.GB10.SveStageOneFrame
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public import IsaWitness.Chip.GB10.SveMemoryAccessTrace
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.St1bBi
open IsaWitness.Std.SveAccess IsaWitness.Std.SimdLength
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

/-- At all four store sites an observed exceptional cycle either handles
Undefined, enters through the branch-target or access gate, or carries the
first failing active byte and its completed prefix through to userEnd. -/
theorem gb10_st1bBi_abort_cycle {real : Type} [SailReal real]
    {base : Nat} {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (site : (s.regs._PC.toNat - base,w) ∈
      [(0xa1ba8,0xe400e000#32),(0xa1bac,0xe401e401#32),
       (0xa1ca8,0xe400e000#32),(0xa1cac,0xe401e401#32)])
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (obs : cycleA64Word s = some w) (above : final.regs.PSTATE.EL ≠ EL0) :
    ∃ drawn sF sX z, ReachExec s sF sX drawn w ∧
      (((__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
          .error (.User (.Error_Undefined ())) z ∧
        execHandler drawn.1 drawn.2 (.Error_Undefined ()) z =
          .error (.User (.Error_ExceptionTaken ())) final) ∨
       ((__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
          .error (.User (.Error_ExceptionTaken ())) z ∧ userEnd z = .ok () final ∧
        let entry := {sX with regs := Register.SEE.set st1bBi.seeIndex sX.regs}
        SveGateReceipt entry.regs z ∨
        ∃ (x : Fields) (u : State), encode x = w ∧ width x = 8 ∧ x.rn.toNat ≠ 31 ∧
          u.regs = entry.regs ∧ u.mem = sX.mem ∧ CycleExecReady u ∧
          (finish x (lengthAt sX.regs).toNat).run u = .error (.User (.Error_ExceptionTaken ())) z ∧
          St1bBiFault x (lengthAt sX.regs).toNat u z)) := by
  obtain ⟨x,word,byte,nonsp⟩ : ∃ x : Fields, encode x = w ∧ width x = 8 ∧ x.rn.toNat ≠ 31 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at site
    rcases site with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact ⟨⟨0,0,0,0,0⟩,by decide +kernel⟩
    · exact ⟨⟨0,1,1,0,1⟩,by decide +kernel⟩
    · exact ⟨⟨0,0,0,0,0⟩,by decide +kernel⟩
    · exact ⟨⟨0,1,1,0,1⟩,by decide +kernel⟩
  have h : (s.regs._PC.toNat - base,w,st1bBiKey) ∈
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
       (0xa1cac,0xe401e401#32,st1bBiKey)] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at site
    rcases site with ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,rfl⟩ <;> rw [a]
    · iterate 5 apply List.mem_cons_of_mem
      exact List.mem_cons_self ..
    · iterate 6 apply List.mem_cons_of_mem
      exact List.mem_cons_self ..
    · iterate 12 apply List.mem_cons_of_mem
      exact List.mem_cons_self ..
    · iterate 13 apply List.mem_cons_of_mem
      exact List.mem_cons_self ..
  rcases (gb10_sve_stage_one_iff H matched aligned view h ok).2.1.mp above with
    ⟨req,draw,poll⟩ | ⟨_,drawn,sF,sX,reach,_,ex,z,bad,paths⟩
  · rw [sve_taken_no_word H draw poll] at obs
    cases obs
  refine ⟨drawn,sF,sX,z,reach,?_⟩
  rcases paths with ⟨taken,done⟩ | ⟨rfl,handled⟩
  · have he : ex = .Error_ExceptionTaken () := by
      cases ex <;> first | contradiction | rfl
    subst ex
    refine .inr ⟨bad,done,?_⟩
    have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
    obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
    have ready := sve_fetch_ready st1bBi (by decide +kernel) rfl H reach
    have mt := sve_fetch_match H reach matched
    have latch := inv.1.1.2.1.2
    rcases gb10_st1bBi_abort_trace (real := real) x sX ready phase latch mt ram access inv
      (.inl nonsp) z (by rw [word]; exact bad) with trap | ⟨u,rest⟩
    · let entry := {sX with regs := Register.SEE.set st1bBi.seeIndex sX.regs}
      have enc : ThisInstrA64 entry.regs := thisInstrA64_iff.2 (thisInstrA64_iff.1 latch)
      exact .inl (sve_memory_access_trace _ entry (v2_see_config ready _)
        (cycleExecReady_see sX st1bBi.seeIndex phase) enc mt trap)
    · exact .inr ⟨x,u,word,byte,nonsp,rest⟩
  · exact .inl ⟨bad,handled⟩

end IsaWitness.Chip.GB10
end
