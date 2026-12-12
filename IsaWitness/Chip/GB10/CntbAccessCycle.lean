/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStageOneIff
public import IsaWitness.Chip.GB10.SveObservedNone
public import IsaWitness.Chip.GB10.CntbAccessTrace
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

/-- An observed CNTB exceptional return either handles Undefined directly
or runs userEnd on the exact access or branch-target exception state. -/
theorem gb10_cntb_access_cycle {real : Type} [SailReal real]
    {base : Nat} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some 0x0420e3e6#32)
    (site : s.regs._PC.toNat - base = 0xa1b8c ∨ s.regs._PC.toNat - base = 0xa1c8c)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (obs : cycleA64Word s = some 0x0420e3e6#32) (above : final.regs.PSTATE.EL ≠ EL0) :
    ∃ drawn sF sX z, ReachExec s sF sX drawn 0x0420e3e6#32 ∧
      (((__DecodeExecute (real := real) .__A64 0x0420e3e6#32 : SailM Unit) sX =
          .error (.User (.Error_Undefined ())) z ∧
        execHandler drawn.1 drawn.2 (.Error_Undefined ()) z =
          .error (.User (.Error_ExceptionTaken ())) final) ∨
       ((__DecodeExecute (real := real) .__A64 0x0420e3e6#32 : SailM Unit) sX =
          .error (.User (.Error_ExceptionTaken ())) z ∧ userEnd z = .ok () final ∧
        SveGateReceipt (Register.SEE.set cntb.seeIndex sX.regs) z)) := by
  have h : (s.regs._PC.toNat - base,0x0420e3e6#32,cntbKey) ∈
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
    rcases site with a | a <;> rw [a]
    · exact List.mem_cons_self ..
    · iterate 7 apply List.mem_cons_of_mem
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
    have ready := sve_fetch_ready cntb (by decide +kernel) rfl H reach
    rw [← eq] at bad
    exact gb10_cntb_access_trace q sX sel ready phase inv.1.1.2.1.2
      (sve_fetch_match H reach matched) z bad
  · exact .inl ⟨bad,handled⟩

end IsaWitness.Chip.GB10
end
