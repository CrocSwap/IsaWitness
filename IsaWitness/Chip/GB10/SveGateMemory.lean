/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
public import IsaWitness.Chip.GB10.SveStageOneExceptions
public import IsaWitness.Chip.GB10.SveErrorMemory
public import IsaWitness.Chip.GB10.SveGateNotAbort
public import IsaWitness.Chip.GB10.SveEndMemory
public import IsaWitness.Chip.GB10.SveUndefinedTrace
public import IsaWitness.Chip.GB10.SveStageOneEntry
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesb
public import IsaWitness.Chip.GB10.CntbAccessCycle
public import IsaWitness.Chip.GB10.WhileloAccessCycle
public import IsaWitness.Chip.GB10.Ld1bBiGateCycle
public import IsaWitness.Chip.GB10.St1bBiAbortCycle
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

open IsaWitness.Std.Forms.Sve IsaWitness.Std.SimdLength

/-- At all fourteen sites, Undefined, branch-target and access exceptions
leave exactly the fetch translation update in memory. A data abort is separate. -/
theorem gb10_sve_gate_memory {real : Type} [SailReal real]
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
    (obs : cycleA64Word s = some w) (above : final.regs.PSTATE.EL ≠ EL0) :
    ∃ drawn sF sX z, ReachExec s sF sX drawn w ∧
      (∃ pa u, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,u) ∧
        sX.mem = applyUpdate c.ee s.mem u) ∧
      final.mem = z.mem ∧
      ((∀ see, SveGateReceipt (Register.SEE.set see sX.regs) z → final.mem = sX.mem) ∧
       ((__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
          .error (.User (.Error_Undefined ())) z → final.mem = sX.mem)) ∧
      (((__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
          .error (.User (.Error_Undefined ())) z ∧
        execHandler drawn.1 drawn.2 (.Error_Undefined ()) z =
          .error (.User (.Error_ExceptionTaken ())) final) ∨
       ((__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
          .error (.User (.Error_ExceptionTaken ())) z ∧ userEnd z = .ok () final ∧
        ((k = cntbKey ∧ SveGateReceipt (Register.SEE.set cntb.seeIndex sX.regs) z) ∨
         (k = whileloKey ∧ SveGateReceipt (Register.SEE.set whilelo.seeIndex sX.regs) z) ∨
         (k = ld1bBiKey ∧
           let entry := {sX with regs := Register.SEE.set ld1bBi.seeIndex sX.regs}
           SveGateReceipt entry.regs z ∨
           ∃ (x : Ld1bBi.Fields) (u : State), Ld1bBi.encode x = w ∧
             u.regs = entry.regs ∧ u.mem = sX.mem ∧ CycleExecReady u ∧
             (Ld1bBi.finish x (lengthAt sX.regs).toNat).run u = .error (.User (.Error_ExceptionTaken ())) z ∧
             Ld1bRegistry.AbortTrace x (lengthAt sX.regs).toNat u z) ∨
         (k = st1bBiKey ∧
           let entry := {sX with regs := Register.SEE.set st1bBi.seeIndex sX.regs}
           SveGateReceipt entry.regs z ∨
           ∃ (x : St1bBi.Fields) (u : State), St1bBi.encode x = w ∧ St1bBi.width x = 8 ∧ x.rn.toNat ≠ 31 ∧
             u.regs = entry.regs ∧ u.mem = sX.mem ∧ CycleExecReady u ∧
             (St1bBi.finish x (lengthAt sX.regs).toNat).run u = .error (.User (.Error_ExceptionTaken ())) z ∧
             St1bBiFault x (lengthAt sX.regs).toNat u z)))) := by
  obtain ⟨drawn,sF,sX,z,reach,paths⟩ := gb10_sve_stage_one_exceptions H matched aligned view h ok obs above
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨q,eq,_⟩ := SveLibc.selected_at h
  have frame := (sve_stage_one_entry H reach aligned view).1
  have last : final.mem = z.mem := by
    rcases paths with ⟨bad,handler⟩ | ⟨dec,done,_⟩
    · obtain ⟨_,_,_,hm,_,_,_,receipt,_⟩ := gb10_sve_undefined_trace H reach mem q eq matched bad handler
      obtain ⟨_,_,_,_,_,_,_,_,_,m,_⟩ := receipt
      exact m.trans hm
    · have outcome := (gb10_sve_fetch_release (real := real) H reach mem q eq matched).2.1.2.2
      rw [dec] at outcome
      have ep : CycleEpilogueReady z := by
        simpa only [CycleOutcomeReady,show IsExceptionTaken (.Error_ExceptionTaken ()) = true from rfl,ite_true] using outcome
      exact (sve_end_memory ep done).1
  refine ⟨drawn,sF,sX,z,reach,frame,last,⟨?_,?_⟩,paths⟩
  · intro see gate
    obtain ⟨phase,_,_,inv⟩ := sve_fetch_frame H reach mem
    have err : ∃ ex, (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z := by
      rcases paths with ⟨bad,_⟩ | ⟨bad,_⟩ <;> exact ⟨_,bad⟩
    obtain ⟨ex,bad⟩ := err
    rcases gb10_sve_error_memory H matched reach h bad with same | ⟨_,_,_,_,abort⟩
    · exact last.trans same
    · exact (sve_gate_not_abort phase inv.1.1.2.1.2 gate abort).elim
  · intro bad
    rcases gb10_sve_error_memory H matched reach h bad with same | ⟨he,_⟩
    · exact last.trans same
    · cases he

end IsaWitness.Chip.GB10
end
