/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveUndefinedRegs
public import IsaWitness.Chip.GB10.SveStageOneExceptions
public import IsaWitness.Chip.GB10.SveTrapFlags
public import IsaWitness.Chip.GB10.SveFlagsFrame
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

/-- Every observed decoder exception retains the initial NZCV, including
Undefined before its handler and taken traps before userEnd. -/
theorem gb10_sve_stage_one_fault_flags {real : Type} [SailReal real]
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
      (z.regs.PSTATE.N = s.regs.PSTATE.N ∧ z.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
       z.regs.PSTATE.C = s.regs.PSTATE.C ∧ z.regs.PSTATE.V = s.regs.PSTATE.V) ∧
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
  refine ⟨drawn,sF,sX,z,reach,?_,paths⟩
  obtain ⟨hn,hz,hc,hv⟩ := sve_fetch_flags H reach
  have lift (see : Int) (r : Regs) (same : r = Register.SEE.set see sX.regs)
      (trap : SveGateReceipt r z ∨ ∃ va acc, SveAbortTrace va acc r z) :
      z.regs.PSTATE.N = s.regs.PSTATE.N ∧ z.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
      z.regs.PSTATE.C = s.regs.PSTATE.C ∧ z.regs.PSTATE.V = s.regs.PSTATE.V := by
    obtain ⟨n,b,c,v⟩ := sve_trap_flags trap
    rw [same] at n b c v
    exact ⟨n.trans hn,b.trans hz,c.trans hc,v.trans hv⟩
  rcases paths with ⟨bad,_⟩ | ⟨_,_,taken⟩
  · obtain ⟨_,regs⟩ := gb10_sve_undefined_regs H matched reach h bad
    rw [regs]
    exact ⟨hn,hz,hc,hv⟩
  rcases taken with ⟨_,gate⟩ | ⟨_,gate⟩ | ⟨_,load⟩ | ⟨_,store⟩
  · exact lift cntb.seeIndex _ rfl (.inl gate)
  · exact lift whilelo.seeIndex _ rfl (.inl gate)
  · rcases load with gate | ⟨x,u,_,hr,_,_,_,trace⟩
    · exact lift ld1bBi.seeIndex _ rfl (.inl gate)
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,abort⟩ := trace
    exact lift _ _ hr (.inr ⟨_,_,abort.2⟩)
  · rcases store with gate | ⟨x,u,_,_,_,hr,_,_,_,trace⟩
    · exact lift st1bBi.seeIndex _ rfl (.inl gate)
    obtain ⟨_,v,_,vr,_,_,_,_,_,_,_,_,_,_,_,_,abort⟩ := trace
    exact lift _ _ (vr.trans hr) (.inr ⟨_,_,abort⟩)

end IsaWitness.Chip.GB10
end
