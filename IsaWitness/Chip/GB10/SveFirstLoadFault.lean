/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.CntbRegistryInv
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.SveSparsePreserved
import all IsaWitness.Chip.GB10.SveCrossMapping
import all IsaWitness.Chip.GB10.SveSparseRuns
import all IsaWitness.Chip.GB10.SveCrossFaultSat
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

variable {s u : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Translate.Cfg}

public theorem first_load_preserved (cfg : ∀ va, cfgAt s va = cfgAt CntbRegistry.start va) (hm : s.mem = CntbRegistry.start.mem)
    (ha : s.regs.PSTATE.nRW = 0#1) (ram : DataMemoryBacked s) (mem : MemPremises s)
    (hI : ExecInvW [] s s) (hq : SveByteReadQ s 1 acc)
    (addr : Int → BitVec 64) (a0 : addr 0 = 4096#64)
    (zt : Fin 32) (d : BitVec 8) (src : BitVec 128) :
    ∃ t, (load 1#16 zt 16 addr acc d src).run s = .error (.User (.Error_ExceptionTaken ())) t ∧
      t.mem = s.mem ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] := by
  have cfg (va : BitVec 64) : cfgAt s va = cfgAt s1 va :=
    (cfg va).trans (CntbRegistry.same_cfg va)
  have hm : s.mem = s1.mem := hm
  obtain ⟨host, wb, regime⟩ := sparse_controls cfg hm
  have c0 : cfgAt s 4096#64 = some wCfg :=
    (cfg _).trans ((UserView.cfgAt_sameVARange s1 4096#64 0#64 (by decide)).trans cfg_eq)
  have me : memOf s = memOf s1 := by unfold memOf; rw [hm]
  obtain ⟨t, bad, kept, pre, silent⟩ :=
    next_byte_preserved ram mem ha hI hq c0 regime (by rw [me]; exact missing_clean)
  refine ⟨t, ?_, kept, pre, silent⟩
  rw [← a0] at bad
  apply (load_fault ..).mpr
  exact ⟨[], 0, [], s, by decide, .nil _, bad⟩

end IsaWitness.Chip.GB10
