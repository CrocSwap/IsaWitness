/- SPDX-License-Identifier: Apache-2.0 -/
module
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

private theorem finish_destination (x : Fields) (vl : Nat) {s t : State} {see : Int}
    (ha : s.regs.PSTATE.nRW = 0#1) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (hr : t.regs = Register.SEE.set see s.regs) (hm : t.mem = s.mem) (live : CycleExecReady t)
    (z : State) (ran : (finish x vl).run t = .ok () z) :
    ∃ value, z.regs._Z = (SimdReg.updateZ (zt x) value s.regs)._Z := by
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
  have frameOk (a : BitVec 64 × BitVec 64)
      (ok : (transfer x mask init data acc a).run v = .ok () z) :
      ∃ value, z.regs._Z = (SimdReg.updateZ (zt x) value s.regs)._Z := by
    rcases ld1b_walk_profile mask (zt x) data init n (address a) witFp
      (by rw [regs,hr]; exact ha) backed ctrl frame hq (by rw [regs,hr]; exact latch)
      (by rw [vr]; exact matchedU) with ⟨_,value,done,post,_⟩ | ⟨_,fault,_⟩
    · cases ok.symm.trans done
      rw [post,regs,hr]
      exact ⟨value,rfl⟩
    · cases ok.symm.trans fault
  split at bad
  · exact frameOk (base x.rn v.regs,offset x.rm v.regs) bad
  · exact frameOk orig bad
end IsaWitness.Chip.GB10.Ld1bBrRegistry

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Forms.Sve.Ld1bBr Forms.Sve.Bytes RegistryV2.Sve SimdLength
set_option autoImplicit false

open RegistryV2 Cycle Cycle.Proof Leak.Sve
set_option maxRecDepth 16000

private theorem keepOther (a b : Regs) (x : Fields) (w : BitVec 32)
    (enc : encode x = w) (val : BitVec 2048) (post : b._Z = (SimdReg.updateZ (zt x) val a)._Z) :
    ∀ j : Fin 32, j.val ≠ (w.extractLsb' 0 5).toNat → b._Z.get j = a._Z.get j := by
  intro j other
  rw [← enc, field_zt] at other
  have ne : j.val ≠ (zt x).val := other
  rw [post]
  exact Vector.getElem_set_ne (xs := a._Z) (x := val) (zt x).isLt j.isLt (Ne.symm ne)

set_option maxHeartbeats 950000 in
theorem gb10_ld1bBr_other_dest {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some ld1bBrKey)
    (ready : Ready ld1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .ok () z) :
    ∀ j : Fin 32, j.val ≠ (q.word.extractLsb' 0 5).toNat →
      z.regs._Z.get j = s.regs._Z.get j := by
  have active := (sve_selected_word q ld1bBr (by simp [patterns]) sel ready).1
  obtain ⟨x,eq⟩ := encode_onto q.word active.2
  rw [← eq] at ran
  obtain ⟨_,u,hr,hm,live,ok⟩ := sve_memory_finish_ok ld1bBr (encode x) s ready phase latch matched
    (k := finish x) (invalid := x.rm == 31#5) (binding x) (decode_eq x) ram mem inv
    (fun _ _ r m p => Ld1bBrRegistry.finish_taken x _ ready.aarch64 latch matched ram mem inv r m p) z ran
  obtain ⟨value,post⟩ := Ld1bBrRegistry.finish_destination x _ ready.aarch64 latch matched ram mem inv hr hm live z ok
  exact keepOther s.regs z.regs x q.word eq value post
end IsaWitness.Chip.GB10
end
