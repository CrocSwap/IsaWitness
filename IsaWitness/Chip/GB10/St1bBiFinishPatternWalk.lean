/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiFinishCompleted
import IsaWitness.Std.Forms.Sve.St1bBi.Access
public import IsaWitness.Chip.GB10.St1bInactiveWalk
import all IsaWitness.Chip.GB10.Ld1bBiFinishFrame
public import IsaWitness.Chip.GB10.St1bWalkProfile
public import IsaWitness.Chip.GB10.SveWalkFrame
public import IsaWitness.Chip.GB10.SveBaseProfile
import IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
public import IsaWitness.Chip.GB10.SveActiveBase
public import IsaWitness.Std.Forms.Sve.St1bBi.Body
import IsaWitness.Chip.GB10.St1bBrGate
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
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
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.St1bBi
open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.SimdLength IsaWitness.Std.SimdAccess
namespace IsaWitness.Chip.GB10
open UserView UserView.Decode Cycle Cycle.Proof
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000


public theorem st1bBi_finish_pattern_walk (x : Fields) (vl : Nat) (s : State)
    (ha : s.regs.PSTATE.nRW = 0#1) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    {s0 : State} {see : Int} (ram : DataMemoryBacked s0) (mem : Mem.Store.MemPremises s0) (inv : ExecInvW [] s0 s0)
    (hr : s.regs = Register.SEE.set see s0.regs) (hm : s.mem = s0.mem)
    (z : State) (ran : (finish x vl).run s = .ok () z) :
    let m := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
    let src := zValue (zt x) vl s.regs
    let addr := address x.imm4.toInt (lanes x vl) (Bytes.base x.rn s.regs)
    ∃ (y : State) (acc : AccessDescriptor), y.regs = s.regs ∧ y.mem = s.mem ∧ SveByteWriteQ y 1 acc ∧
      Completed (fun i => Mem_set (addr i) 1 acc (lowByte src (width x) i))
        ((List.range' 0 (lanes x vl)).filter fun i => Mask.active m (width x) i) y z := by
  let mask := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
  let t := bumpState 6698 s
  let ks := lengthSites (streaming t.regs) t.regs
  let r := BtiStep.bumpsState ks t
  let d := bumpState 6699 r
  let u := skipState (Mem.accVectorSites d.regs) (bumpState 769 d)
  have ms := St1bBrRegistry.bumps_mem ks t
  have mu := St1bBrRegistry.bumps_mem (Mem.accVectorSites d.regs) (bumpState 769 d)
  have dr : d.regs = s.regs := BtiStep.bumpsState_regs ks t
  have ur : u.regs = s.regs := (BtiStep.bumpsState_regs _ _).trans dr
  obtain ⟨orig,ho⟩ := undef_pure (.bits 64) trivial (nextLabel 6698 s) t
  obtain ⟨init,hi⟩ := undef_pure (.bits vl) trivial (nextLabel 6699 r) d
  let acc := Mem.accSVEV2 .MemOp_STORE false true (x.rn.toNat != 31) (Mem.adDraw d) d.regs
  let idle := transfer x mask acc orig init
  let fetch := Prog.peek (Bytes.base x.rn) fun ptr => readSized (zValue (zt x) vl) (transfer x mask acc ptr)
  have cut : (finish x vl).run s = (selectBase x.rn (Mask.anyActive mask (width x)) idle fetch).run u := by
    have pm : pValue (pg x) _ t.regs = mask := rfl
    unfold finish
    rw [Prog.run_choose,ho]
    change (readSized (pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8))) (fun m => .choose 6699 (.bits vl)
      (fun j => access x m j orig))).run t = _
    rw [Bytes.readSized_run,pm,Prog.run_choose]
    simp only [d, r, ks] at hi
    rw [hi]
    change (access x mask init orig).run d = _
    rw [access,Mem.accSVEProgV2_run]
    <;> rfl
  obtain ⟨v,vr,vm,_,err⟩ := Ld1bRegistry.base_ok _ _ _ _ u
    (Decode.cycleExecReady_sameRegs ur phase) (ur.symm ▸ matched) (cut.symm.trans ran)
  have same := vr.trans ur
  have memory := vm.trans (mu.1.trans ms.1)
  have hq (y : State) (r : y.regs = s.regs) : SveByteWriteQ y 1 acc := by
    unfold acc
    rw [show d.regs = y.regs from dr.trans r.symm]
    exact sveByteWriteQ_accSVEV2 y _ _ _ _
  intro m src addr
  cases active : Mask.anyActive mask (width x)
  · rw [active,ite_eq_right (by decide : ¬ false = true)] at err
    refine ⟨v,acc,same,memory,hq v same,(store_completed ..).mp ?_⟩
    have idleEq : idle = .done := sve_inactive_store mask init _ _ acc (width_valid x) active
    rw [idleEq] at err
    rw [lanes,sve_inactive_store m src _ addr acc (width_valid x) active]
    exact err
  · rw [active,ite_eq_left rfl] at err
    unfold fetch at err
    rw [Prog.run_peek,Bytes.readSized_run] at err
    let y := BtiStep.bumpsState (lengthSites (streaming v.regs) v.regs) v
    have yr : y.regs = s.regs := (BtiStep.bumpsState_regs _ v).trans same
    refine ⟨y,acc,yr,(St1bBrRegistry.bumps_mem _ v).1.trans memory,hq y yr,(store_completed ..).mp ?_⟩
    rw [show Bytes.base x.rn v.regs = Bytes.base x.rn s.regs by rw [same],
      show zValue (zt x) vl v.regs = zValue (zt x) vl s.regs by rw [same]] at err
    exact err

end IsaWitness.Chip.GB10
