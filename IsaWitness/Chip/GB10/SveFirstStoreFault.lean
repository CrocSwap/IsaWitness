/- SPDX-License-Identifier: Apache-2.0 -/
module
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

private theorem first_store_preserved (cfg : ∀ va, cfgAt s va = cfgAt s1 va) (hm : s.mem = s1.mem)
    (ha : s.regs.PSTATE.nRW = 0#1) (ram : DataMemoryBacked s) (mem : MemPremises s)
    (hI : ExecInvW [] s s) (hq : SveByteWriteQ s 1 acc)
    (addr : Int → BitVec 64) (a0 : addr 0 = 4096#64) :
    ∃ t, (Forms.Sve.Bytes.store 1#16 0xab#128 8 16 addr acc).run s =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      t.mem = s.mem ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] := by
  obtain ⟨host, wb, regime⟩ := sparse_controls cfg hm
  have c0 : cfgAt s 4096#64 = some wCfg :=
    (cfg _).trans ((UserView.cfgAt_sameVARange s1 4096#64 0#64 (by decide)).trans cfg_eq)
  have badMap : (translate wCfg (memOf s) wrAccess 4096#64).alts.all
      (fun a => match a.outcome, a.update with | .fault .., none => true | _, _ => false) = true := by
    have me : memOf s = memOf (st false) := by unfold memOf; rw [hm]
    rw [me,memOf_st]
    decide +kernel
  obtain ⟨t, bad, pre, silent, kept⟩ := next_store ram mem ha hI hq c0 regime 0xab#8 badMap
  refine ⟨t, ?_, kept, pre, silent⟩
  rw [← a0] at bad
  apply (store_fault ..).mpr
  exact ⟨[], 0, [], s, by decide, .nil _, bad⟩

end IsaWitness.Chip.GB10
