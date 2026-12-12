/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bByteTrace
import all IsaWitness.Chip.GB10.Ld1bAbortPost
public import IsaWitness.Chip.GB10.Ld1bCompletedPost
public import IsaWitness.Chip.GB10.Ld1bByteTerminal
public import IsaWitness.Std.Forms.Sve.Bytes.TransferFault
public import IsaWitness.Chip.GB10.Ld1bBiOneLanePhase
public import IsaWitness.Chip.GB10.Ld1bBiExactTransfer
import all IsaWitness.Chip.GB10.Ld1bBiOneLanePhase
import all IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Forms.Sve.Bytes.Walk
import all IsaWitness.Std.Forms.Sve.Bytes.Load
import all IsaWitness.Std.Base.Memory.Call
import all IsaWitness.Std.Base.Schema.Defs

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.Leak.Sve
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
variable {W : Footprint} {sX s t : State} {acc : AccessDescriptor} {p vl : Nat}

/-- In the ordered active-lane list, every read before the failing one
completed. The first failing read is the source of the entry receipt. -/
@[expose] public def Ld1bPrefixFault (mask : BitVec p) (lanes : Nat) (addr : Int → BitVec 64)
    (acc : AccessDescriptor) (s z : State) : Prop :=
  ∃ (done : List Nat) (i : Nat) (rest : List Nat) (u : State),
    ((List.range' 0 lanes).filter fun j : Nat => Mask.active mask 8 j) = done ++ i :: rest ∧
    Completed (fun j : Nat => Mem_read (addr j) 1 acc) done s u ∧
    u.regs = s.regs ∧ ExecInvW [] s u ∧
    Mem_read (addr i) 1 acc u = .error (.User (.Error_ExceptionTaken ())) z ∧
    SveAbortTrace (addr i) acc s.regs z

public theorem ld1b_prefix_fault (mask : BitVec p) (zt : Fin 32) (data : BitVec 8) (result : BitVec vl)
    (lanes : Nat) (addr : Int → BitVec 64) {z : State}
    (ha : s.regs.PSTATE.nRW = 0#1) (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s)
    (inv : ExecInvW [] s s) (hq : SveByteReadQ s 1 acc)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ran : (load mask zt lanes addr acc data result).run s = .error (.User (.Error_ExceptionTaken ())) z) :
    Ld1bPrefixFault mask lanes addr acc s z := by
  obtain ⟨pre,j,rest,u,cut,done,bad⟩ := (load_fault ..).mp ran
  obtain ⟨next,regs⟩ := prefix_inv addr witFp ha ram mem inv hq latch matched done
  rcases ld1b_byte_trace ram mem next (read_fixed inv hq u) (regs.symm ▸ latch)
      (regs.symm ▸ matched) (addr j) with ⟨_,_,ok,_⟩ | ⟨_,err,trace⟩
  · cases bad.symm.trans ok
  · cases bad.symm.trans err
    rw [regs] at trace
    exact ⟨pre,j,rest,u,cut,done,regs,next,bad,trace⟩

end IsaWitness.Chip.GB10
