/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStageOneIff
public import IsaWitness.Chip.GB10.SveObservedNone
public import IsaWitness.Chip.GB10.Ld1bBiAbortTrace
import all IsaWitness.Std.Cycle.OutcomeDefs
public import IsaWitness.Chip.GB10.Ld1bBiStageOneFrame
public import IsaWitness.Chip.GB10.SveStageOneEntry
public import IsaWitness.Chip.GB10.SveStageOneFrame
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Ld1bBi
open IsaWitness.Std.SveAccess IsaWitness.Std.SimdLength
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

/-- An observed exceptional load cycle either handles Undefined directly
or runs userEnd on the exact gate or data-abort state. -/
theorem gb10_ld1bBi_abort_cycle {real : Type} [SailReal real]
    {base : Nat} {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (site : (s.regs._PC.toNat - base,w) ∈
      [(0xa1ba0,0xa400a020#32),(0xa1ba4,0xa401a421#32),
       (0xa1ca0,0xa400a020#32),(0xa1ca4,0xa401a421#32)])
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (obs : cycleA64Word s = some w) (above : final.regs.PSTATE.EL ≠ EL0) :
    ∃ drawn sF sX z, ReachExec s sF sX drawn w ∧
      (((__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
          .error (.User (.Error_Undefined ())) z ∧
        execHandler drawn.1 drawn.2 (.Error_Undefined ()) z =
          .error (.User (.Error_ExceptionTaken ())) final) ∨
       ((__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
          .error (.User (.Error_ExceptionTaken ())) z ∧ userEnd z = .ok () final ∧
        let entry := {sX with regs := Register.SEE.set ld1bBi.seeIndex sX.regs}
        let bti := featureAt entry.regs .FEAT_BTI
        (withVL fun _ => gate bti (EodCases.eodW bti (checkSVE .done))).run entry =
          .error (.User (.Error_ExceptionTaken ())) z ∨
        ∃ (x : Fields) (u : State), encode x = w ∧ u.regs = entry.regs ∧ u.mem = sX.mem ∧
          CycleExecReady u ∧
          (finish x (lengthAt sX.regs).toNat).run u = .error (.User (.Error_ExceptionTaken ())) z ∧
          Ld1bRegistry.AbortTrace x (lengthAt sX.regs).toNat u z)) := by
  have baseOk : (w.extractLsb' 5 5).toNat ≠ 31 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at site
    rcases site with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide +kernel
  have h : (s.regs._PC.toNat - base,w,ld1bBiKey) ∈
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
    · iterate 3 apply List.mem_cons_of_mem
      exact List.mem_cons_self ..
    · iterate 4 apply List.mem_cons_of_mem
      exact List.mem_cons_self ..
    · iterate 10 apply List.mem_cons_of_mem
      exact List.mem_cons_self ..
    · iterate 11 apply List.mem_cons_of_mem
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
    obtain ⟨q,eq,_,sel,_⟩ := SveLibc.selected_at h
    have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
    obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
    have ready := sve_fetch_ready ld1bBi (by decide +kernel) rfl H reach
    rw [← eq] at bad baseOk ⊢
    exact gb10_ld1bBi_abort_trace q sX sel ready phase inv.1.1.2.1.2
      (sve_fetch_match H reach matched) ram access inv z bad baseOk
  · exact .inl ⟨bad,handled⟩

end IsaWitness.Chip.GB10
end
