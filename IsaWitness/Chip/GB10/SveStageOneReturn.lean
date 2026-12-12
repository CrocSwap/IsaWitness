/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStageOneExceptions
import IsaWitness.Chip.GB10.SveGateReturn
import IsaWitness.Chip.GB10.SveByteReturn
import IsaWitness.Chip.GB10.SveReachedPc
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

theorem gb10_sve_stage_one_return {real : Type} [SailReal real]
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
      (((__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
          .error (.User (.Error_Undefined ())) z ∧
        execHandler drawn.1 drawn.2 (.Error_Undefined ()) z =
          .error (.User (.Error_ExceptionTaken ())) final) ∨
       ((__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
          .error (.User (.Error_ExceptionTaken ())) z ∧ userEnd z = .ok () final ∧
        z.regs.PSTATE.EL ≠ EL0 ∧
        z.regs.bank_BitVec_64 (Exception.elrOf z.regs.PSTATE.EL) = s.regs._PC)) := by
  obtain ⟨drawn,sF,sX,z,reach,result⟩ :=
    gb10_sve_stage_one_exceptions H matched aligned view h ok obs above
  refine ⟨drawn,sF,sX,z,reach,?_⟩
  rcases result with undef | ⟨dec,done,path⟩
  · exact .inl undef
  refine .inr ⟨dec,done,?_⟩
  have pc := (sve_reached_pc H reach).1
  have guard (see : Int) (gate : SveGateReceipt (Register.SEE.set see sX.regs) z) :
      z.regs.PSTATE.EL ≠ EL0 ∧
      z.regs.bank_BitVec_64 (Exception.elrOf z.regs.PSTATE.EL) = s.regs._PC :=
    ⟨(sve_gate_return gate).1,(sve_gate_return gate).2.1.trans pc⟩
  have data (see : Int) {u : State} (regs : u.regs = Register.SEE.set see sX.regs)
      (r : (z.regs.PSTATE.EL = EL1 ∨ z.regs.PSTATE.EL = EL2) ∧
        z.regs.bank_BitVec_64 (Exception.elrOf z.regs.PSTATE.EL) = u.regs._PC) :
      z.regs.PSTATE.EL ≠ EL0 ∧
      z.regs.bank_BitVec_64 (Exception.elrOf z.regs.PSTATE.EL) = s.regs._PC := by
    rw [regs] at r
    exact ⟨by rcases r.1 with e | e <;> rw [e] <;> decide,r.2.trans pc⟩
  rcases path with ⟨_,g⟩ | ⟨_,g⟩ | ⟨_,g | ⟨x,u,_,regs,_,_,_,fault⟩⟩ |
      ⟨_,g | ⟨x,u,_,_,_,regs,_,_,_,fault⟩⟩
  · exact guard _ g
  · exact guard _ g
  · exact guard ld1bBi.seeIndex g
  · exact data ld1bBi.seeIndex regs (sve_byte_return (.inl ⟨x,fault⟩))
  · exact guard st1bBi.seeIndex g
  · exact data st1bBi.seeIndex regs (sve_byte_return (.inr ⟨x,fault⟩))
end IsaWitness.Chip.GB10
end
