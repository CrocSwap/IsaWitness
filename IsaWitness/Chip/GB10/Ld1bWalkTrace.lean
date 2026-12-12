/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bByteTrace
import all IsaWitness.Chip.GB10.Ld1bWalkProfile
public import IsaWitness.Chip.GB10.Ld1bAbortPost
import all IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Forms.Sve.Bytes.Walk
import all IsaWitness.Std.Forms.Sve.Bytes.Load
import all IsaWitness.Std.Forms.Sve.Write.Vector
import all IsaWitness.Std.Base.Memory.Call
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Base.Draw
import all IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.SimdLengthQuery

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.Leak.Sve
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
variable {W : Footprint} {sX s : State} {acc : AccessDescriptor} {p vl : Nat}

/-- A failing walk identifies an active lane in range. Its byte read,
abort and architectural exception entry share the same final state. -/
@[expose] public def Ld1bLaneAbort (mask : BitVec p) (start lanes : Nat) (addr : Int → BitVec 64)
    (acc : AccessDescriptor) (r : Regs) (t : State) : Prop :=
  ∃ (i : Nat) (before : State), start ≤ i ∧ i < start + lanes ∧ Mask.active mask 8 i = true ∧
    before.regs = r ∧ Mem_read (addr i) 1 acc before = .error (.User (.Error_ExceptionTaken ())) t ∧
    SveAbortTrace (addr i) acc r t

private theorem extend_left {mask : BitVec p} {start n : Nat} {addr : Int → BitVec 64}
    {r : Regs} {t : State} (h : Ld1bLaneAbort mask (start+1) n addr acc r t) :
    Ld1bLaneAbort mask start (n+1) addr acc r t := by
  obtain ⟨i,u,lo,hi,tail⟩ := h
  exact ⟨i,u,by omega,by omega,tail⟩

public theorem ld1b_walk_trace (mask : BitVec p) (zt : Fin 32) (data : BitVec 8) (result : BitVec vl)
    (lanes : Nat) (addr : Int → BitVec 64)
    (hw : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : Mem.Store.MemPremises sX)
    (inv : ExecInvW W sX s) (hq : SveByteReadQ s 1 acc)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    (∃ t u, (load mask zt lanes addr acc data result).run s = .ok () t ∧
      t.regs = SimdReg.updateZ zt u s.regs ∧ t.regs.FeatureImpl = s.regs.FeatureImpl) ∨
    ∃ t, (load mask zt lanes addr acc data result).run s =
      .error (.User (.Error_ExceptionTaken ())) t ∧ Ld1bLaneAbort mask 0 lanes addr acc s.regs t := by
  unfold load
  generalize (0 : Nat) = start
  generalize (data, result) = b
  induction lanes generalizing start b s with
  | zero =>
    obtain ⟨t,u,w,hr⟩ := write_profile zt b.2 s
    exact .inl ⟨t,u,w,hr,by rw [hr]; rfl⟩
  | succ n ih =>
    rw [walk,loadStep]
    cases act : Mask.active mask 8 start
    · simp only [Bool.false_eq_true,ite_false]
      rcases ih inv hq latch matched (start+1) (b.1,Fill.put start 0#8 b.2) with ok | ⟨t,bad,h⟩
      · exact .inl ok
      · exact .inr ⟨t,bad,extend_left h⟩
    · simp only [ite_true,Prog.run_call,Call.run,Mem.Call.run]
      rcases ld1b_byte_trace ram mem inv hq latch matched (addr start) with
        ⟨v,r,ok,hr⟩ | ⟨t,bad,hEl⟩
      · have pre := memReadPremiseV2_of_sveByteReadQ (va := addr start) ram mem inv hq
        have good := memRead_runOK2_of_premiseV2 hw ha inv pre
        rw [ok] at good ⊢
        have next := ih ((runOK2_ok _ _).mp good) (read_fixed inv hq r)
          (hr.symm ▸ latch) (hr.symm ▸ matched) (start+1) (v,Fill.put start v b.2)
        rw [hr] at next
        rcases next with ok | ⟨t,bad,h⟩
        · exact .inl ok
        · exact .inr ⟨t,bad,extend_left h⟩
      · rw [bad]
        exact .inr ⟨t,rfl,start,s,Nat.le_refl _,by omega,act,rfl,bad,hEl⟩

end IsaWitness.Chip.GB10
