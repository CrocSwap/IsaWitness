/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bWalkTrace
import all IsaWitness.Chip.GB10.St1bCompletedPost
import all IsaWitness.Chip.GB10.SveSparseRuns
import all IsaWitness.Chip.GB10.SveCrossMapping
import all IsaWitness.Chip.GB10.SveStoreMapping
import all IsaWitness.Chip.GB10.SveCrossFaultSat
import all IsaWitness.Chip.GB10.SveStoreFaultSat
public import IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
public import IsaWitness.Chip.GB10.WBMapSat
import all IsaWitness.Chip.GB10.WBMapSat
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
import all IsaWitness.Std.Cycle.Proof.S3GapReadArgs
import all IsaWitness.Std.Arch.Memory.Defs.StoreStmt
import all IsaWitness.Std.Kit.Translate.Internal.View
import all IsaWitness.Std.Cycle.Proof.S3MemStateFacts
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3TypedSingleBytes
import all IsaWitness.Std.Cycle.Proof.Sve.S3BytePremises
import all IsaWitness.Std.Arch.Fetch.FetchReadAgree

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Leak
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Chip.GB10.S3StoreOkSat IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

open IsaWitness.Std.Leak.Sve IsaWitness.Std.Forms.Sve.Bytes

variable {s : State} {acc : AccessDescriptor}

open IsaWitness.Std.UserView IsaWitness.Chip

/-- The same descriptor is used at both active lanes. Lane 1 is inactive,
and the write at lane 2 fails before the remaining active lane 5. -/
private theorem st1b_partial_pair (cfg : ∀ va, cfgAt s va = cfgAt s1 va) (hm : s.mem = s1.mem)
    (ha : s.regs.PSTATE.nRW = 0#1) (ram : DataMemoryBacked s) (mem : MemPremises s)
    (hI : ExecInvW [] s s) (hq : SveByteWriteQ s 1 acc)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (addr : Int → BitVec 64) (a0 : addr 0 = 4094#64) (a2 : addr 2 = 4096#64)
    (z : State) (ran : (Forms.Sve.Bytes.store 0x25#16 0xab#128 8 16 addr acc).run s =
        .error (.User (.Error_ExceptionTaken ())) z) :
    ∃ u : State, Mem_set 4094#64 1 acc 0xab#8 s = .ok () u ∧
      u.mem = s.mem.insert 0x20ffe 0xab#8 ∧ z.mem = u.mem ∧
      Completed (fun j : Nat => Mem_set (addr j) 1 acc (lowByte 0xab#128 8 j)) [0] s u ∧
      Mem_set 4096#64 1 acc 0#8 u = .error (.User (.Error_ExceptionTaken ())) z ∧
      SveAbortTrace 4096#64 acc s.regs z := by
  obtain ⟨host, wb, regime⟩ := sparse_controls cfg hm
  have c0 : cfgAt s 4094#64 = some wCfg :=
    (cfg _).trans ((UserView.cfgAt_sameVARange s1 4094#64 0#64 (by decide)).trans cfg_eq)
  have me : memOf s = memOf s1 := by unfold memOf; rw [hm]
  obtain ⟨u, ok, put⟩ := first_store (pa := 0x20ffe) ram mem hI hq c0 (by rw [me]; exact wrMapped) 0xab#8
  obtain ⟨inv, pre, tr⟩ := write_step witFp ha ram mem host wb hq hI ok
  have c2 : cfgAt u 4096#64 = some wCfg :=
    (inv.1.1.2.2.2.2.1 4096#64).trans ((cfg _).trans ((UserView.cfgAt_sameVARange s1 4096#64 0#64 (by decide)).trans cfg_eq))
  have after : memOf u = fun a => if a == 0x20ffe then 0xab#8 else memOf s1 a := by
    funext a
    unfold memOf
    rw [put, hm, Std.ExtHashMap.getD_insert]
    simp only [beq_iff_eq, eq_comm (a := a)]
  obtain ⟨t, bad, post, silent, kept⟩ := next_store ram mem ha inv
    (write_fixed hI hq u) c2 regime 0#8 (by rw [after]; exact wrMissing)
  have done : Completed (fun j : Nat => Mem_set (addr j) 1 acc (lowByte 0xab#128 8 j)) [0] s u := by
    rw [← a0] at ok
    exact .cons ok (.nil _)
  have actual : (Forms.Sve.Bytes.store 0x25#16 0xab#128 8 16 addr acc).run s =
      .error (.User (.Error_ExceptionTaken ())) t := by
    rw [← a2] at bad
    exact (store_fault ..).mpr ⟨[0],2,[5],u,by decide,done,bad⟩
  cases actual.symm.trans ran
  have same : u.regs = s.regs :=
    (completed_inv addr (lowByte 0xab#128 8) ha ram mem (write_fixed hI hq) done hI).2
  obtain ⟨_,receipt⟩ := st1b_byte_trace ram mem inv (write_fixed hI hq u)
    (same.symm ▸ latch) (same.symm ▸ matched) bad
  rw [same] at receipt
  exact ⟨u,ok,put,kept,done,bad,receipt⟩

end IsaWitness.Chip.GB10
