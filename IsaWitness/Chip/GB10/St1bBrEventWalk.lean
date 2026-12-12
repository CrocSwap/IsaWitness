/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiFinishCompleted
import IsaWitness.Std.Forms.Sve.St1bBr.Access
public import IsaWitness.Chip.GB10.St1bInactiveWalk
import all IsaWitness.Chip.GB10.Ld1bBiFinishFrame
public import IsaWitness.Chip.GB10.St1bWalkProfile
public import IsaWitness.Chip.GB10.SveWalkFrame
public import IsaWitness.Chip.GB10.SveBaseProfile
import IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
public import IsaWitness.Chip.GB10.SveActiveBase
public import IsaWitness.Std.Forms.Sve.St1bBr.Body
import IsaWitness.Chip.GB10.St1bBrGate
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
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

public import IsaWitness.Chip.GB10.St1bBrFinishPatternWalk
public import IsaWitness.Chip.GB10.St1bBrStageOnePc
public import IsaWitness.Chip.GB10.SveMemoryFinishOk
public import IsaWitness.Chip.GB10.SveMemoryProfile
public import IsaWitness.Chip.GB10.St1bBrFinishTaken
import IsaWitness.Std.Forms.Sve.St1bBr.Binding
import IsaWitness.Std.Forms.Sve.St1bBr.Decode
public import IsaWitness.Chip.GB10.St1bBrEntryRelease
import IsaWitness.Std.Forms.Sve.St1bBr.Encode
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
public import IsaWitness.Chip.GB10.SveMemoryFinishEvents
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.St1bBr
open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.SimdLength IsaWitness.Std.SimdAccess
namespace IsaWitness.Chip.GB10
open UserView UserView.Decode Cycle Cycle.Proof
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000


public theorem st1bBr_finish_event_walk (x : Fields) (vl : Nat) (s : State)
    (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs)
    (z : State) (ran : (finish x vl).run s = .ok () z) :
    let m := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
    let src := zValue (zt x) vl s.regs
    let addr := address (Bytes.base x.rn s.regs,offset x.rm s.regs)
    ∃ (y : State) (acc : AccessDescriptor), y.regs = s.regs ∧ y.mem = s.mem ∧ y.events = s.events ∧ SveByteWriteQ y 1 acc ∧
      Completed (fun i => Mem_set (addr i) 1 acc (lowByte src (width x) i))
        ((List.range' 0 (lanes x vl)).filter fun i => Mask.active m (width x) i) y z := by
  let mask := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
  let t := bumpState 6550 s
  let ks := lengthSites (streaming t.regs) t.regs
  let r := BtiStep.bumpsState ks t
  let i := bumpState 6551 r
  let d := bumpState 6552 i
  let a := skipState (Mem.accVectorSites d.regs) (bumpState 769 d)
  have dr : d.regs = s.regs := BtiStep.bumpsState_regs ks t
  have ar : a.regs = d.regs := BtiStep.bumpsState_regs _ _
  obtain ⟨orig,ho⟩ := undef_pure (.bits 64) trivial (nextLabel 6550 s) t
  obtain ⟨off,hf⟩ := undef_pure (.bits 64) trivial (nextLabel 6551 r) i
  obtain ⟨init,hi⟩ := undef_pure (.bits vl) trivial (nextLabel 6552 i) d
  let acc := Mem.accSVEV2 .MemOp_STORE false true true (Mem.adDraw d) d.regs
  let fetch := Prog.peek (base x.rn) fun ptr => .peek (offset x.rm) fun v =>
    readSized (zValue (zt x) vl) (transfer x mask acc (ptr,v))
  let idle := transfer x mask acc (orig,off) init
  have ur := ar.trans dr
  have ms := St1bBrRegistry.bumps_mem ks t
  have mu := St1bBrRegistry.bumps_mem (Mem.accVectorSites d.regs) (bumpState 769 d)
  have cut : (finish x vl).run s = (selectBase x.rn (Mask.anyActive mask (width x)) idle fetch).run a := by
    have hm : pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) t.regs = mask := rfl
    unfold finish
    rw [Prog.run_choose,ho]
    change (readSized (pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8))) (fun v => .choose 6551 (.bits 64)
      (fun j => .choose 6552 (.bits vl) (fun k => access x v k orig j)))).run t = _
    rw [Bytes.readSized_run,hm,Prog.run_choose]
    simp only [i, r, ks] at hf
    rw [hf]
    change (Prog.choose 6552 (.bits vl) _).run i = _
    rw [Prog.run_choose,hi]
    change (access x mask init orig off).run d = _
    rw [access, Mem.accSVEProgV2_run]
  obtain ⟨v,vr,vm,ve,err⟩ := Ld1bRegistry.base_ok _ _ _ _ a
    (Decode.cycleExecReady_sameRegs ur phase) (ur.symm ▸ matched) (cut.symm.trans ran)
  have same := vr.trans ur
  have memory := vm.trans (mu.1.trans ms.1)
  have events := ve.trans (mu.2.trans ms.2)
  have hq (y : State) (r : y.regs = s.regs) : SveByteWriteQ y 1 acc := by
    unfold acc
    rw [show d.regs = y.regs from dr.trans r.symm]
    exact sveByteWriteQ_accSVEV2 y _ _ _ _
  intro m src addr
  cases active : Mask.anyActive mask (width x)
  · rw [active,ite_eq_right (by decide : ¬ false = true)] at err
    refine ⟨v,acc,same,memory,events,hq v same,(store_completed ..).mp ?_⟩
    have idleEq : idle = .done := sve_inactive_store mask init _ _ acc (width_valid x) active
    rw [idleEq] at err
    rw [lanes,sve_inactive_store m src _ addr acc (width_valid x) active]
    exact err
  · rw [active,ite_eq_left rfl] at err
    unfold fetch at err
    rw [Prog.run_peek,Prog.run_peek,Bytes.readSized_run] at err
    let y := BtiStep.bumpsState (lengthSites (streaming v.regs) v.regs) v
    have yr : y.regs = s.regs := (BtiStep.bumpsState_regs _ v).trans same
    refine ⟨y,acc,yr,(St1bBrRegistry.bumps_mem _ v).1.trans memory,(St1bBrRegistry.bumps_mem _ v).2.trans events,hq y yr,(store_completed ..).mp ?_⟩
    rw [show Bytes.base x.rn v.regs = Bytes.base x.rn s.regs by rw [same],
      show offset x.rm v.regs = offset x.rm s.regs by rw [same],
      show zValue (zt x) vl v.regs = zValue (zt x) vl s.regs by rw [same]] at err
    exact err

end IsaWitness.Chip.GB10
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Forms.Sve Forms.Sve.St1bBr Forms.Sve.Bytes RegistryV2.Sve SimdLength
set_option autoImplicit false

open RegistryV2 Cycle Cycle.Proof

theorem gb10_st1bBr_event_walk {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some st1bBrKey)
    (ready : Ready st1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (z : State) (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .ok () z) :
    ∃ x : Fields, encode x = q.word ∧ (x.rm == 31#5) = false ∧ z.regs = Register.SEE.set st1bBr.seeIndex s.regs ∧
    let vl := (lengthAt s.regs).toNat
    let m := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
    let src := zValue (zt x) vl s.regs
    let addr := address (Bytes.base x.rn s.regs,offset x.rm s.regs)
    ∃ (y : State) (acc : AccessDescriptor), y.regs = Register.SEE.set st1bBr.seeIndex s.regs ∧ y.mem = s.mem ∧ y.events = s.events ∧ SveByteWriteQ y 1 acc ∧
      Completed (fun i => Mem_set (addr i) 1 acc (lowByte src (width x) i))
        ((List.range' 0 (lanes x vl)).filter fun i => Mask.active m (width x) i) y z := by
  have active := (sve_selected_word q st1bBr (by simp [patterns]) sel ready).1
  obtain ⟨x,word⟩ := encode_onto q.word active.2
  rw [← word] at ran
  have encAt (u : State) (hr : u.regs = Register.SEE.set st1bBr.seeIndex s.regs) :
      ThisInstrA64 u.regs := by
    rw [hr]
    exact thisInstrA64_iff.2 (thisInstrA64_iff.1 latch)
  obtain ⟨valid,u,hr,hm,he,ph,good⟩ := sve_memory_finish_events st1bBr (encode x) s ready phase latch matched
    (k := finish x) (invalid := x.rm == 31#5) (binding x) (decode_eq x) ram mem inv
    (fun _ y hy my py => st1bBr_finish_taken x _ y (by rw [hy]; exact ready.aarch64)
      py (encAt y hy) (by rw [hy]; exact matched) ram mem inv hy my) z ran
  have reg := st1bBr_finish_frame x _ u (by rw [hr]; exact ready.aarch64) ph (encAt u hr)
    (by rw [hr]; exact matched) ram mem inv hr hm z good
  obtain ⟨y,d,r,m,e,q,walk⟩ := st1bBr_finish_event_walk x _ u ph (by rw [hr]; exact matched) z good
  rw [hr] at walk
  exact ⟨x,word,valid,reg.trans hr,y,d,r.trans hr,m.trans hm,e.trans he,q,walk⟩

end IsaWitness.Chip.GB10
end
