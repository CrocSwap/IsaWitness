/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.Sve.S3BytePremises
public import IsaWitness.Std.Forms.Sve.Bytes.TransferFault
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK.Defs
import all IsaWitness.Std.Cycle.OutcomeDefs

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Forms.Sve.Bytes
namespace IsaWitness.Std.Cycle.Proof.Sve
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {W : Footprint} {sX s t : State} {acc : AccessDescriptor} {p vl : Nat}

private theorem prefix_inv {α : Type} {call : Nat → SailM α} {done : List Nat}
    (safe : ∀ i u, ExecInvW W sX u →
      RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (call i u))
    (h : Completed call done s t) (inv : ExecInvW W sX s) : ExecInvW W sX t := by
  induction h with
  | nil => exact inv
  | @cons i is u v y z ok _ ih =>
    have good := safe i u inv
    rw [ok] at good
    exact ih ((runOK2_ok _ _).mp good)

private theorem first_receipt {α : Type} {call : Nat → SailM α} {active : List Nat}
    (inv : ExecInvW W sX s)
    (fault : FirstFault call active s (.User (.Error_ExceptionTaken ())) t)
    (safe : ∀ i u, ExecInvW W sX u →
      RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (call i u)) :
    ExcTakenDone W sX t := by
  obtain ⟨_, i, _, u, _, pre, bad⟩ := fault
  have good := safe i u (prefix_inv safe pre inv)
  rw [bad] at good
  simpa [RunOK2, IsExceptionTaken] using good.2

public theorem higher_el (h : ExcTakenDone W sX t) : t.regs.PSTATE.EL ≠ 0#2 := by
  obtain ⟨_, ⟨el, _, _, _, levels, _, target, _⟩, _⟩ := h
  rw [target]
  rcases levels with rfl | rfl | rfl <;> decide

/-- The prefix transports the execution invariant to the failing read.
The receipt is measured from the original instruction state. -/
public theorem load_receipt (mask : BitVec p) (zt : Fin 32) (lanes : Nat) (addr : Int → BitVec 64)
    (data : BitVec 8) (result : BitVec vl)
    (hw : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : Mem.Store.MemPremises sX)
    (inv : ExecInvW W sX s) (hq : SveByteReadQ s 1 acc)
    (ran : (load mask zt lanes addr acc data result).run s = .error (.User (.Error_ExceptionTaken ())) t) :
    ExcTakenDone W sX t := by
  apply first_receipt inv ((load_fault mask zt lanes addr acc data result s _ t).mp ran)
  intro i u hi
  have fixed : SveByteReadQ u 1 acc := by
    obtain ⟨n,k,hw',hr,at0,rc,ex,ord,el,ss,tx,rest⟩ := hq
    obtain ⟨he,hs,ht⟩ := accFixed_of_execInvW inv el ss tx
    exact ⟨n,k,hw',hr,at0,rc,ex,ord,.inr he,.inr hs,.inr ht,rest⟩
  exact memRead_runOK2_of_premiseV2 hw ha hi
    (memReadPremiseV2_of_sveByteReadQ (va := addr i) ram mem hi fixed)

private theorem write_bound (va : BitVec 64) (v : BitVec (1 * 8))
    (hw : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : Mem.Store.MemPremises sX)
    (inv : ExecInvW W sX s) (hq : SveByteWriteQ s 1 acc)
    (u : State) (hi : ExecInvW W sX u) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (Mem_set va 1 acc v u) := by
  have fixed : SveByteWriteQ u 1 acc := by
    obtain ⟨n,k,hw',hr,at0,rc,ex,aq,ap,rl,el,ss,tx,rest⟩ := hq
    obtain ⟨he,hs,ht⟩ := accFixed_of_execInvW inv el ss tx
    exact ⟨n,k,hw',hr,at0,rc,ex,aq,ap,rl,.inr he,.inr hs,.inr ht,rest⟩
  have pre := memWritePremiseV2_of_sveByteWriteQ (va := va) hw ha ram mem hi v fixed
  exact memWrite_runOK2_of_premiseV2 hw ha ram hi pre

/-- Earlier writes remain in the prefix. The first failed store gives
the receipt without a writeback or rollback hypothesis. -/
public theorem store_receipt (mask : BitVec p) (src : BitVec vl) (w lanes : Nat) (addr : Int → BitVec 64)
    (hw : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : Mem.Store.MemPremises sX)
    (inv : ExecInvW W sX s) (hq : SveByteWriteQ s 1 acc)
    (ran : (store mask src w lanes addr acc).run s = .error (.User (.Error_ExceptionTaken ())) t) :
    ExcTakenDone W sX t := by
  have fault := (store_fault mask src w lanes addr acc s _ t).mp ran
  exact first_receipt inv fault (fun i => write_bound (addr (Int.ofNat i)) (lowByte src w (Int.ofNat i)) hw ha ram mem inv hq)

end IsaWitness.Std.Cycle.Proof.Sve
