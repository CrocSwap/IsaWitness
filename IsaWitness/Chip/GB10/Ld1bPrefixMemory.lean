/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bByteMemory
public import IsaWitness.Chip.GB10.Ld1bPrefixFault
import IsaWitness.Chip.GB10.Ld1bInactiveMask
import IsaWitness.Chip.GB10.SveEmptyMask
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
@[expose] public def Ld1bPrefixMemory (mask : BitVec p) (lanes : Nat) (addr : Int → BitVec 64)
    (acc : AccessDescriptor) (s z : State) : Prop :=
  ∃ (done : List Nat) (i : Nat) (rest : List Nat) (u : State),
    ((List.range' 0 lanes).filter fun j : Nat => Mask.active mask 8 j) = done ++ i :: rest ∧
    Completed (fun j : Nat => Mem_read (addr j) 1 acc) done s u ∧
    u.regs = s.regs ∧ ExecInvW [] s u ∧
    Mem_read (addr i) 1 acc u = .error (.User (.Error_ExceptionTaken ())) z ∧
    SveAbortTrace (addr i) acc s.regs z ∧ Ld1bFaultMemory (addr i) acc u z

public theorem ld1b_prefix_memory (mask : BitVec p) (zt : Fin 32) (data : BitVec 8) (result : BitVec vl)
    (lanes : Nat) (addr : Int → BitVec 64) {z : State}
    (ha : s.regs.PSTATE.nRW = 0#1) (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s)
    (inv : ExecInvW [] s s) (hq : SveByteReadQ s 1 acc)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ran : (load mask zt lanes addr acc data result).run s = .error (.User (.Error_ExceptionTaken ())) z) :
    Ld1bPrefixMemory mask lanes addr acc s z := by
  obtain ⟨pre,j,rest,u,cut,done,regs,next,bad,trace⟩ :=
    ld1b_prefix_fault mask zt data result lanes addr ha ram mem inv hq latch matched ran
  rcases ld1b_byte_memory ram mem next (read_fixed inv hq u) (regs.symm ▸ latch)
      (regs.symm ▸ matched) (addr j) with ⟨_,_,ok,_⟩ | ⟨_,err,effect⟩
  · cases bad.symm.trans ok
  · cases bad.symm.trans err
    exact ⟨pre,j,rest,u,cut,done,regs,next,bad,trace,effect⟩

public theorem ld1b_fault_active {mask : BitVec p} {lanes : Nat} {addr : Int → BitVec 64}
    (fault : Ld1bPrefixMemory mask lanes addr acc s t) : Mask.anyActive mask 8 = true := by
  obtain ⟨pre,j,rest,u,cut,_⟩ := fault
  have hit : j ∈ ((List.range' 0 lanes).filter fun i : Nat => Mask.active mask 8 i) := by
    rw [cut]
    simp
  have active := (List.mem_filter.mp hit).2
  apply Classical.byContradiction
  intro off
  have empty := (ld1b_inactive_mask mask).1 (Bool.eq_false_iff.mpr off)
  rw [empty,sve_active_zero] at active
  contradiction

end IsaWitness.Chip.GB10
