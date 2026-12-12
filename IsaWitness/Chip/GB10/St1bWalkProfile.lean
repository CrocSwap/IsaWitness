/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bCompletedPost
public import IsaWitness.Chip.GB10.St1bByteAbort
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

/-- The generic ST1B transfer preserves the whole register file on success.
Every failing walk takes the exception, so no non-taken handler is reachable. -/
public theorem st1b_walk_profile {p vl : Nat} (mask : BitVec p) (src : BitVec vl)
    (w lanes : Nat) (addr : Int → BitVec 64) {acc : AccessDescriptor} {s : State}
    (ha : s.regs.PSTATE.nRW = 0#1) (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s)
    (inv : ExecInvW [] s s) (hq : SveByteWriteQ s 1 acc)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    match (store mask src w lanes addr acc).run s with
    | .ok _ t => t.regs = s.regs
    | .error e _ => e = .User (.Error_ExceptionTaken ()) := by
  cases ran : (store mask src w lanes addr acc).run s with
  | ok v t =>
    cases v
    have done := (store_completed ..).mp ran
    exact (completed_inv addr (lowByte src w) ha ram mem (write_fixed inv hq) done inv).2
  | error e t =>
    obtain ⟨_,_,_,u,_,done,bad⟩ := (store_fault ..).mp ran
    have after := completed_inv addr (lowByte src w) ha ram mem (write_fixed inv hq) done inv
    have same : u.regs = s.regs := after.2
    exact (st1b_byte_abort ram mem after (write_fixed inv hq u)
      (same.symm ▸ latch) (same.symm ▸ matched) bad).1

end IsaWitness.Chip.GB10
