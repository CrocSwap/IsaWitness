/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiAbortCycle
public import IsaWitness.Chip.GB10.St1bPartial
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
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
first failing active byte and its completed prefix with the exact memory at cycle exit. -/
theorem gb10_st1b_partial_memory {real : Type} [SailReal real]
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
          St1bPartial x (lengthAt sX.regs).toNat u z final)) := by
  obtain ⟨drawn,sF,sX,z,reach,paths⟩ := gb10_st1bBi_abort_cycle H matched aligned view site ok obs above
  refine ⟨drawn,sF,sX,z,reach,?_⟩
  rcases paths with undef | ⟨dec,done,store⟩
  · exact .inl undef
  refine .inr ⟨dec,done,?_⟩
  rcases store with gate | ⟨x,u,word,byte,nonsp,hr,hm,phase,ran,fault⟩
  · exact .inl gate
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
  obtain ⟨q,eq,_⟩ := SveLibc.selected_at h
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨_,ram,access,inv⟩ := sve_fetch_frame H reach mem
  have outcome := (gb10_sve_fetch_release (real := real) H reach mem q eq matched).2.1.2.2
  rw [dec] at outcome
  have ep : CycleEpilogueReady z := by
    simpa only [CycleOutcomeReady,show IsExceptionTaken (.Error_ExceptionTaken ()) = true from rfl,ite_true] using outcome
  exact .inr ⟨x,u,word,byte,nonsp,hr,hm,phase,ran,
    st1b_partial ram access inv (sve_fetch_match H reach matched) hr hm phase fault ep done⟩

end IsaWitness.Chip.GB10
end
