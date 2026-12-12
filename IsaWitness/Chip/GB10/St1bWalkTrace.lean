/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bCompletedPost
public import IsaWitness.Chip.GB10.St1bByteTrace
import all IsaWitness.Chip.GB10.St1bCompletedPost
import all IsaWitness.Chip.GB10.SveCntdTerminal
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Model.UserView.LocAlg
import all IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome

namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak.Sve
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode Forms.Sve.Bytes IsaWitness.Chip
set_option autoImplicit false
set_option maxHeartbeats 1200000

open IsaWitness.Std.Forms.Sve

@[expose] public def St1bWalkTrace {p vl : Nat} (mask : BitVec p) (src : BitVec vl)
    (w lanes : Nat) (addr : Int → BitVec 64) (acc : AccessDescriptor) (s z : State) : Prop :=
  ∃ (done : List Nat) (i : Nat) (rest : List Nat) (u : State),
    ((List.range' 0 lanes).filter fun i : Nat => Mask.active mask w i) = done ++ i :: rest ∧
    Completed (fun j : Nat => Mem_set (addr j) 1 acc (lowByte src w j)) done s u ∧
    u.regs = s.regs ∧ ExecInvW [] s u ∧
    Mem_set (addr i) 1 acc (lowByte src w i) u = .error (.User (.Error_ExceptionTaken ())) z ∧
    SveAbortTrace (addr i) acc s.regs z

public theorem st1b_walk_trace {p vl : Nat} (mask : BitVec p) (src : BitVec vl)
    (w lanes : Nat) (addr : Int → BitVec 64) {acc : AccessDescriptor} {s z : State}
    (ha : s.regs.PSTATE.nRW = 0#1) (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s)
    (inv : ExecInvW [] s s) (hq : SveByteWriteQ s 1 acc)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ran : (store mask src w lanes addr acc).run s = .error (.User (.Error_ExceptionTaken ())) z) :
    St1bWalkTrace mask src w lanes addr acc s z := by
  obtain ⟨pre,i,rest,u,cut,done,bad⟩ := (store_fault ..).mp ran
  have after := completed_inv addr (lowByte src w) ha ram mem (write_fixed inv hq) done inv
  have same : u.regs = s.regs := after.2
  obtain ⟨_,trace⟩ := st1b_byte_trace ram mem after (write_fixed inv hq u)
    (same.symm ▸ latch) (same.symm ▸ matched) bad
  rw [same] at trace
  exact ⟨pre,i,rest,u,cut,done,same,after,bad,trace⟩

end IsaWitness.Chip.GB10
