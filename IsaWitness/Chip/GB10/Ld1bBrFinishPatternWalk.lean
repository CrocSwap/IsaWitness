/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.Ld1bBiIdleEffect
public import IsaWitness.Chip.GB10.Ld1bInactiveMask
public import IsaWitness.Std.Forms.Sve.Bytes.LoadCompleted
import all IsaWitness.Std.Forms.Sve.Bytes.Load
import all IsaWitness.Std.Kit.SimdReg.Defs
public import IsaWitness.Chip.GB10.SveMemoryFinishOk
import all IsaWitness.Chip.GB10.Ld1bBrFinishTaken
import IsaWitness.Std.Forms.Sve.Ld1bBr.Binding
import IsaWitness.Std.Forms.Sve.Ld1bBr.Decode
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
public import IsaWitness.Chip.GB10.Ld1bBrExactQuery
public import IsaWitness.Chip.GB10.Ld1bBrEntryRelease
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Encode
import all IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Std.Forms.Sve.Bytes.Read
public import IsaWitness.Chip.GB10.Ld1bBrInactiveRelease
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns

import all IsaWitness.Chip.GB10.Ld1bBiFinishFrame
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.Base.Readiness
public import IsaWitness.Chip.GB10.SveBaseProfile
public import IsaWitness.Chip.GB10.Ld1bWalkProfile
public import IsaWitness.Chip.GB10.SveWalkFrame
import all IsaWitness.Chip.GB10.S3StraddleSat
import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
public import IsaWitness.Chip.GB10.Ld1bBrGate
public import IsaWitness.Chip.GB10.Ld1bBrDecodeOutcome
import all IsaWitness.Std.Forms.Sve.Bytes.ReadRun
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Kit.Memory.Internal.AccDescSVEAll
import all IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Std.Base.Schema.Defs
import IsaWitness.Std.Base.Draw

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

/-- Ordered active byte reads and the resulting vector write, with the
architectural base and offset even when the predicate is empty. -/
@[expose] public def PatternWalk (x : Fields) (vl : Nat) (r : Regs) (s z : State) : Prop :=
  let n := Sail.Int.toNatChecked (Int.ediv vl 8)
  let mask := pValue (pg x) n r
  let addr := address (base x.rn r,offset x.rm r)
  ∃ (v last : State) (acc : AccessDescriptor) (data : BitVec 8) (init : BitVec vl)
      (value : BitVec 2048),
    v.regs = r ∧ v.mem = s.mem ∧ SveByteReadQ v 1 acc ∧
    (load mask (zt x) n addr acc data init).run v = .ok () z ∧
    Completed (fun i => Mem_read (addr i) 1 acc)
      ((List.range' 0 n).filter fun i => Mask.active mask 8 i) v last ∧
    z.events = last.events ∧ z.regs = SimdReg.updateZ (zt x) value r

public theorem finish_pattern_walk (x : Fields) (vl : Nat) {s t : State} {see : Int}
    (ha : s.regs.PSTATE.nRW = 0#1) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (hr : t.regs = Register.SEE.set see s.regs) (hm : t.mem = s.mem) (live : CycleExecReady t)
    (z : State) (ran : (finish x vl).run t = .ok () z) :
    PatternWalk x vl t.regs t z := by
  let n := Sail.Int.toNatChecked (Int.ediv vl 8)
  let mask := pValue (pg x) n t.regs
  obtain ⟨u,acc,data,init,ur,um,_,⟨seed,desc⟩,orig,go⟩ := finish_descriptor vl x t mask rfl
  have matchedU : MatchesChipFull gb10 u.regs := by rw [ur,hr]; exact matched
  obtain ⟨v,vr,vm,_,bad⟩ := Ld1bRegistry.base_ok _ _ _ _ u
    (Decode.cycleExecReady_sameRegs ur live) matchedU (go.symm.trans ran)
  have regs := vr.trans ur
  obtain ⟨backed,ctrl,frame⟩ := sve_walk_frame ram mem inv (regs.trans hr)
    (vm.trans (um.trans hm)) (Decode.cycleExecReady_sameRegs regs live)
  have hq : SveByteReadQ v 1 acc := by
    rw [desc,← vr]
    exact sveByteReadQ_accSVEV2 v false true true seed
  let a := (base x.rn t.regs,offset x.rm t.regs)
  have ok : (load mask (zt x) n (address a) acc data init).run v = .ok () z := by
    split at bad
    · rw [Prog.run_peek,Prog.run_peek,regs] at bad
      exact bad
    · rename_i h
      have zero := (ld1b_inactive_mask mask).mp (Bool.eq_false_iff.mpr h)
      have idle (b : BitVec 64 × BitVec 64) :
          transfer x mask init data acc b = transfer x mask init data acc a := by
        unfold transfer load
        rw [zero,Ld1bRegistry.idle_walk_zero (p := n) _ _ _ _ _ _ (fun j _ => sve_active_zero _ 8 j),
          Ld1bRegistry.idle_walk_zero (p := n) _ _ _ _ _ _ (fun j _ => sve_active_zero _ 8 j)]
      rw [idle orig] at bad
      exact bad
  obtain ⟨last,reads,events⟩ := load_completed mask (zt x) n (address a) acc data init v z ok
  rcases ld1b_walk_profile mask (zt x) data init n (address a) witFp
    (by rw [regs,hr]; exact ha) backed ctrl frame hq (by rw [regs,hr]; exact latch)
    (by rw [vr]; exact matchedU) with ⟨_,value,done,post,_⟩ | ⟨_,fault,_⟩
  · cases ok.symm.trans done
    rw [regs] at post
    exact ⟨v,last,acc,data,init,value,regs,vm.trans um,hq,ok,reads,events,post⟩
  · cases ok.symm.trans fault

end IsaWitness.Chip.GB10.Ld1bBrRegistry
