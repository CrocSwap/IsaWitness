/- SPDX-License-Identifier: Apache-2.0 -/
module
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

private theorem finish_descriptor (vl : Nat) (x : Fields) (s : State)
    (mask : BitVec (Sail.Int.toNatChecked (Int.ediv vl 8))) (read : pValue (pg x) _ s.regs = mask) :
    ∃ (u : State) (acc : AccessDescriptor) (data : BitVec 8) (init : BitVec vl),
      u.regs = s.regs ∧ u.mem = s.mem ∧ u.events = s.events ∧
      (∃ seed, acc = Mem.accSVEV2 .MemOp_LOAD false true true seed u.regs) ∧
      ∃ a : BitVec 64 × BitVec 64, (finish x vl).run s =
        (selectBase x.rn (Mask.anyActive mask 8) (transfer x mask init data acc a)
          (.peek (base x.rn) fun ptr => .peek (offset x.rm) fun v =>
            transfer x mask init data acc (ptr, v))).run u := by
  let t := bumpState 5923 s
  let ks := lengthSites (streaming t.regs) t.regs
  let r := BtiStep.bumpsState ks t
  let i := bumpState 5924 r
  let j := bumpState 5925 i
  let d := bumpState 5926 j
  let u := skipState (Mem.accVectorSites d.regs) (bumpState 769 d)
  have dr : d.regs = s.regs := BtiStep.bumpsState_regs ks t
  have ur : u.regs = d.regs := BtiStep.bumpsState_regs _ _
  have ms := bumps_mem ks t
  have mu := bumps_mem (Mem.accVectorSites d.regs) (bumpState 769 d)
  obtain ⟨orig,ho⟩ := undef_pure (.bits 64) trivial (nextLabel 5923 s) t
  obtain ⟨init,hi⟩ := undef_pure (.bits vl) trivial (nextLabel 5924 r) i
  obtain ⟨data,hd⟩ := undef_pure (.bits 8) trivial (nextLabel 5925 i) j
  obtain ⟨off,hf⟩ := undef_pure (.bits 64) trivial (nextLabel 5926 j) d
  let acc := Mem.accSVEV2 .MemOp_LOAD false true true (Mem.adDraw d) d.regs
  refine ⟨u,acc,data,init,ur.trans dr,mu.1.trans ms.1,mu.2.trans ms.2,⟨Mem.adDraw d,by rw [ur]⟩,(orig,off),?_⟩
  have hm : pValue (pg x) _ t.regs = mask := read
  unfold finish
  rw [Prog.run_choose,ho]
  change (readSized (pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8))) (fun v => .choose 5924 (.bits vl)
    (fun j => .choose 5925 (.bits 8) (fun k => .choose 5926 (.bits 64) (access x v j k orig))))).run t = _
  rw [Bytes.readSized_run,hm,Prog.run_choose]
  simp only [i, r, ks] at hi
  rw [hi]
  change (Prog.choose 5925 (.bits 8) _).run i = _
  rw [Prog.run_choose,hd]
  change (Prog.choose 5926 (.bits 64) _).run j = _
  rw [Prog.run_choose,hf]
  change (access x mask init data orig off).run d = _
  rw [access,Mem.accSVEProgV2_run]


/-- Both address choices reach the same kind of byte walk. SP checks and
the walk itself can only raise an already taken exception. -/
public theorem finish_taken (x : Fields) (vl : Nat) {s t : State} {see : Int}
    (ha : s.regs.PSTATE.nRW = 0#1) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (hr : t.regs = Register.SEE.set see s.regs) (hm : t.mem = s.mem) (live : CycleExecReady t)
    (ex : exception) (z : State) (ran : (finish x vl).run t = .error (.User ex) z) :
    IsExceptionTaken ex = true := by
  apply Classical.byContradiction
  intro nt
  let n := Sail.Int.toNatChecked (Int.ediv vl 8)
  let mask := pValue (pg x) n t.regs
  obtain ⟨u,acc,data,init,ur,um,_,⟨seed,desc⟩,orig,go⟩ := finish_descriptor vl x t mask rfl
  have matchedU : MatchesChipFull gb10 u.regs := by rw [ur,hr]; exact matched
  obtain ⟨v,vr,vm,_,bad⟩ := sve_base_profile _ _ _ _ u
    (Decode.cycleExecReady_sameRegs ur live) matchedU (go.symm.trans ran) nt
  have regs := vr.trans ur
  obtain ⟨backed,ctrl,frame⟩ := sve_walk_frame ram mem inv (regs.trans hr)
    (vm.trans (um.trans hm)) (Decode.cycleExecReady_sameRegs regs live)
  have hq : SveByteReadQ v 1 acc := by
    rw [desc,← vr]
    exact sveByteReadQ_accSVEV2 v false true true seed
  have reject (a : BitVec 64 × BitVec 64)
      (err : (transfer x mask init data acc a).run v = .error (.User ex) z) : False := by
    rcases ld1b_walk_profile mask (zt x) data init n (address a) witFp
      (by rw [regs,hr]; exact ha) backed ctrl frame hq (by rw [regs,hr]; exact latch)
      (by rw [vr]; exact matchedU) with ⟨_,_,ok,_⟩ | ⟨_,fault,_⟩
    · unfold transfer at err
      rw [ok] at err
      cases err
    · unfold transfer at err
      rw [fault] at err
      cases err
      exact nt rfl
  split at bad
  · exact reject (base x.rn v.regs,offset x.rm v.regs) bad
  · exact reject orig bad

end IsaWitness.Chip.GB10.Ld1bBrRegistry
