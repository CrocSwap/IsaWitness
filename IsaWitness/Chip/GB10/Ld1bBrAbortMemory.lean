/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bPrefixMemory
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

/-- The prefix consists of successful active reads in order. The faulting
read contributes only its translation update to the prefix memory. -/
@[expose] public def AbortMemory (x : Fields) (vl : Nat) (r : Regs) (s z : State) : Prop :=
  let n := Sail.Int.toNatChecked (Int.ediv vl 8)
  let mask := pValue (pg x) n r
  let addr := address (base x.rn r,offset x.rm r)
  ∃ (v : State) (acc : AccessDescriptor),
    v.regs = r ∧ v.mem = s.mem ∧ SveByteReadQ v 1 acc ∧
    Mask.anyActive mask 8 = true ∧ Ld1bPrefixMemory mask n addr acc v z

public theorem finish_abort_memory (x : Fields) (vl : Nat) {s t : State}
    (ha : s.regs.PSTATE.nRW = 0#1) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (hr : t.regs = Register.SEE.set RegistryV2.Sve.ld1bBr.seeIndex s.regs) (hm : t.mem = s.mem) (live : CycleExecReady t)
    (z : State) (ran : (finish x vl).run t = .error (.User (.Error_ExceptionTaken ())) z) :
    z.mem = s.mem ∨ AbortMemory x vl t.regs s z := by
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
      (err : (transfer x mask init data acc a).run v = .error (.User (.Error_ExceptionTaken ())) z) :
      Ld1bPrefixMemory mask n (address a) acc v z := by
    have mt : MatchesChipFull gb10 v.regs := by rw [vr]; exact matchedU
    exact ld1b_prefix_memory mask (zt x) data init n (address a)
      (by rw [regs,hr]; exact ha) backed ctrl frame hq (by rw [regs,hr]; exact latch) mt err
  split at bad
  · rw [Prog.run_peek,Prog.run_peek,regs] at bad
    have fault := resultAt (base x.rn t.regs,offset x.rm t.regs) bad
    exact .inr ⟨v,acc,regs,vm.trans (um.trans hm),hq,ld1b_fault_active fault,fault⟩
  · rename_i inactive
    exact False.elim (inactive (ld1b_fault_active (resultAt orig bad)))

end IsaWitness.Chip.GB10.Ld1bBrRegistry

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Forms.Sve Forms.Sve.Ld1bBr Forms.Sve.Bytes RegistryV2.Sve SimdLength
set_option autoImplicit false

open RegistryV2 Cycle Cycle.Proof

theorem gb10_ld1bBr_abort_memory {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some ld1bBrKey)
    (ready : Ready ld1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    {ex : exception} (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .error (.User ex) z)
    : z.mem = s.mem ∨ ex = .Error_ExceptionTaken () ∧
      ∃ x : Fields, encode x = q.word ∧ (x.rm == 31#5) = false ∧
        Ld1bBrRegistry.AbortMemory x (lengthAt s.regs).toNat
          (Register.SEE.set ld1bBr.seeIndex s.regs) s z := by
  have active := (sve_selected_word q ld1bBr (by simp [patterns]) sel ready).1
  obtain ⟨x,eq⟩ := encode_onto q.word active.2
  rw [← eq] at ran
  rcases sve_decoder_error_cut ld1bBr (encode x) s ready phase latch matched
    (k := finish x) (invalid := x.rm == 31#5) (binding x) (decode_eq x) ram mem inv
    (fun _ y hy my py => Ld1bBrRegistry.finish_taken x _ ready.aarch64 latch matched
      ram mem inv hy my py) z ran with
    same | ⟨valid,u,hr,hm,ph,bad⟩
  · exact .inl same
  have tk := Ld1bBrRegistry.finish_taken x _ ready.aarch64 latch matched ram mem inv hr hm ph ex z bad
  have kind : ex = .Error_ExceptionTaken () := by cases ex <;> first | contradiction | rfl
  subst ex
  rcases Ld1bBrRegistry.finish_abort_memory x _ ready.aarch64 latch matched ram mem inv hr hm ph z bad with same | walk
  · exact .inl same
  · rw [hr] at walk
    exact .inr ⟨rfl,x,eq,valid,walk⟩

end IsaWitness.Chip.GB10
end
