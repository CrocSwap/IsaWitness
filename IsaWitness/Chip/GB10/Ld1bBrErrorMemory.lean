/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bPrefixFault
import all IsaWitness.Chip.GB10.Ld1bBrFinishTaken
public import IsaWitness.Chip.GB10.SveBaseProfile
public import IsaWitness.Chip.GB10.Ld1bWalkProfile
public import IsaWitness.Chip.GB10.SveWalkFrame
import all IsaWitness.Chip.GB10.S3StraddleSat
import all IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
public import IsaWitness.Chip.GB10.Ld1bBrGate
public import IsaWitness.Chip.GB10.Ld1bBrDecodeOutcome
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.ReadRun
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Kit.Memory.Internal.AccDescSVEAll
import all IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Std.Base.Schema.Defs
import IsaWitness.Std.Base.Draw

import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Model.SimdAccess
public import IsaWitness.Chip.GB10.SveMemoryFinishError
import all IsaWitness.Std.Base.Readiness
public import IsaWitness.Chip.GB10.SveMemoryLevel
public import IsaWitness.Chip.GB10.Ld1bBrFinishTaken
import IsaWitness.Std.Forms.Sve.Ld1bBr.Binding
import IsaWitness.Std.Forms.Sve.Ld1bBr.Decode
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
public import IsaWitness.Chip.GB10.Ld1bBrEntryRelease
import IsaWitness.Std.Forms.Sve.Ld1bBr.Encode
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
public import IsaWitness.Chip.GB10.SveBaseMemory
public import IsaWitness.Chip.GB10.SveDecoderErrorCut
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Ld1bBr
open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.SimdLength IsaWitness.Std.SimdAccess
open IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10.Ld1bBrRegistry
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000
open IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Leak.Sve

/-- The walk starts after SEE and retains the actual descriptor, access
order, prefix state and faulting byte. -/
@[expose] public def FaultWalk (s z : State) : Prop :=
  ∃ (v : State) (p : Nat) (mask : BitVec p) (addr : Int → BitVec 64) (acc : AccessDescriptor),
    v.regs = Register.SEE.set RegistryV2.Sve.ld1bBr.seeIndex s.regs ∧ v.mem = s.mem ∧
    CycleExecReady v ∧ SveByteReadQ v 1 acc ∧ Ld1bPrefixFault mask p addr acc v z

public theorem finish_error_memory (x : Fields) (vl : Nat) {s t : State}
    (ha : s.regs.PSTATE.nRW = 0#1) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (hr : t.regs = Register.SEE.set RegistryV2.Sve.ld1bBr.seeIndex s.regs) (hm : t.mem = s.mem) (live : CycleExecReady t)
    (z : State) (ran : (finish x vl).run t = .error (.User (.Error_ExceptionTaken ())) z) :
    z.mem = s.mem ∨ FaultWalk s z := by
  let n := Sail.Int.toNatChecked (Int.ediv vl 8)
  let mask := pValue (pg x) n t.regs
  obtain ⟨u,acc,data,init,ur,um,_,⟨seed,desc⟩,orig,go⟩ := finish_descriptor vl x t mask rfl
  have matchedU : MatchesChipFull gb10 u.regs := by rw [ur,hr]; exact matched
  rcases sve_base_memory _ _ _ _ u
    (Decode.cycleExecReady_sameRegs ur live) matchedU (go.symm.trans ran) with saved | ⟨v,vr,vm,_,bad⟩
  · exact .inl (saved.trans (um.trans hm))
  have regs := vr.trans ur
  obtain ⟨backed,ctrl,frame⟩ := sve_walk_frame ram mem inv (regs.trans hr)
    (vm.trans (um.trans hm)) (Decode.cycleExecReady_sameRegs regs live)
  have hq : SveByteReadQ v 1 acc := by
    rw [desc,← vr]
    exact sveByteReadQ_accSVEV2 v false true true seed
  have resultAt (a : BitVec 64 × BitVec 64)
      (err : (transfer x mask init data acc a).run v = .error (.User (.Error_ExceptionTaken ())) z) : z.mem = s.mem ∨ FaultWalk s z := by
    have mt : MatchesChipFull gb10 v.regs := by rw [vr]; exact matchedU
    exact .inr ⟨v,n,mask,address a,acc,regs.trans hr,vm.trans (um.trans hm),
      Decode.cycleExecReady_sameRegs regs live,hq,
      ld1b_prefix_fault mask (zt x) data init n (address a)
        (by rw [regs,hr]; exact ha) backed ctrl frame hq (by rw [regs,hr]; exact latch) mt err⟩
  split at bad
  · exact resultAt (base x.rn v.regs,offset x.rm v.regs) bad
  · exact resultAt orig bad

end IsaWitness.Chip.GB10.Ld1bBrRegistry

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Forms.Sve Forms.Sve.Ld1bBr Forms.Sve.Bytes RegistryV2.Sve SimdLength
set_option autoImplicit false

open RegistryV2 Cycle Cycle.Proof

theorem gb10_ld1bBr_fault_walk {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some ld1bBrKey)
    (ready : Ready ld1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    {ex : exception} (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .error (.User ex) z)
    : z.mem = s.mem ∨ ex = .Error_ExceptionTaken () ∧ Ld1bBrRegistry.FaultWalk s z := by
  have active := (sve_selected_word q ld1bBr (by simp [patterns]) sel ready).1
  obtain ⟨x,eq⟩ := encode_onto q.word active.2
  rw [← eq] at ran
  rcases sve_decoder_error_cut ld1bBr (encode x) s ready phase latch matched
    (k := finish x) (invalid := x.rm == 31#5) (binding x) (decode_eq x) ram mem inv
    (fun _ y hy my py => Ld1bBrRegistry.finish_taken x _ ready.aarch64 latch matched
      ram mem inv hy my py) z ran with
    same | ⟨_,u,hr,hm,ph,bad⟩
  · exact .inl same
  have tk := Ld1bBrRegistry.finish_taken x _ ready.aarch64 latch matched ram mem inv hr hm ph ex z bad
  have kind : ex = .Error_ExceptionTaken () := by cases ex <;> first | contradiction | rfl
  subst ex
  exact (Ld1bBrRegistry.finish_error_memory x _ ready.aarch64 latch matched ram mem inv hr hm ph z bad).imp_right
    (fun walk => ⟨rfl,walk⟩)

theorem gb10_ld1bBr_error_memory {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some ld1bBrKey)
    (ready : Ready ld1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    {ex : exception} (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .error (.User ex) z)
    : z.mem = s.mem ∨ ex = .Error_ExceptionTaken () ∧
      ∃ va acc, SveAbortTrace va acc (Register.SEE.set ld1bBr.seeIndex s.regs) z := by
  rcases gb10_ld1bBr_fault_walk q s sel ready phase latch matched ram mem inv z ran with
    same | ⟨taken,v,p,m,addr,acc,regs,_,_,_,_,i,_,_,_,_,_,_,_,trace⟩
  · exact .inl same
  rw [regs] at trace
  exact .inr ⟨taken,_,_,trace⟩

end IsaWitness.Chip.GB10
end
