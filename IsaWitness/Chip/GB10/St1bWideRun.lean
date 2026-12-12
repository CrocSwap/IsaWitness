/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.St1bWideRead
import all IsaWitness.Chip.GB10.St1bWideMap
import all IsaWitness.Chip.GB10.St1bPairMapping
import all IsaWitness.Chip.GB10.SveSparseRuns
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.Bytes.StoreCompleted
import all IsaWitness.Chip.GB10.SveStoreMapping
import all IsaWitness.Chip.GB10.SveStoreFaultSat
import all IsaWitness.Std.Arch.Fetch.FetchReadAgree
import all IsaWitness.Std.Cycle.DataMemory
public import IsaWitness.Chip.GB10.Ld1bRegistryLoad
public import IsaWitness.Chip.GB10.Ld1bRegistryMemory
public import IsaWitness.Chip.GB10.SveCrossFaultSat
import all IsaWitness.Chip.GB10.CntbRegistryInv
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.SveCrossMapping
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
public import IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
public import IsaWitness.Chip.GB10.WBMapSat
import all IsaWitness.Chip.GB10.WBMapSat
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
import all IsaWitness.Std.Cycle.Proof.S3GapReadArgs
import all IsaWitness.Std.Arch.Memory.Defs.StoreStmt
import all IsaWitness.Std.Kit.Translate.Internal.View

import all IsaWitness.Std.Arch.Memory.Defs.MemPlanStmt
import all IsaWitness.Std.Cycle.Proof.S3MemStateFacts
import all IsaWitness.Std.Cycle.Proof.Sve.S3BytePremises
import all IsaWitness.Std.Cycle.Proof.Sve.S3ByteScope
import all IsaWitness.Std.Base.Memory.Call
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Leak
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Chip.GB10.S3StoreOkSat IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
namespace IsaWitness.Chip.GB10.St1bRegistry.Pair
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.Leak.Sve

/-- Two completed stores. The second translation sees the first byte. -/
private theorem wide_run {s : State} {acc : AccessDescriptor}
    (cfg : ∀ va, cfgAt s va = cfgAt s1 va) (hm : s.mem = s1.mem)
    (ha : s.regs.PSTATE.nRW = 0#1) (ram : DataMemoryBacked s) (mem : MemPremises s)
    (inv : ExecInvW [] s s) (hq : SveByteWriteQ s 1 acc)
    (addr : Int → BitVec 64) (a0 : addr 0 = 4092#64) (a2 : addr 1 = 4093#64) :
    ∃ t : State, (Forms.Sve.Bytes.store 0x101#16 0x11223344556677cd88776655443322ab#128 64 2 addr acc).run s = .ok () t ∧
      t.mem = (s.mem.insert 0x20ffc 0xab#8).insert 0x20ffd 0xcd#8 ∧
      t.mem.get? 0x20ffc = some 0xab#8 ∧ el0ReadByte? t 4092#64 = some 0xab#8 ∧ el0ReadByte? t 4093#64 = some 0xcd#8 ∧
      t.mem.get? 0x20ffd = some 0xcd#8 ∧ EventsPrefix s t ∧
      dataVATraceV3 (eventDelta s t) = [(some 4092, 1, true),(some 4093, 1, true)] := by
  obtain ⟨host,wb,_⟩ := sparse_controls cfg hm
  have c0 : cfgAt s 4092#64 = some wCfg :=
    (cfg _).trans ((UserView.cfgAt_sameVARange s1 4092#64 0#64 (by decide)).trans cfg_eq)
  have phys : memOf s = memOf s1 := by unfold memOf; rw [hm]
  obtain ⟨u,ok,put⟩ := first_store (pa := 0x20ffc) ram mem inv hq c0 (by rw [phys]; exact wrFirst) 0xab#8
  obtain ⟨mid,pre,tr⟩ := write_step witFp ha ram mem host wb hq inv ok
  have c2 : cfgAt u 4093#64 = some wCfg :=
    (mid.1.1.2.2.2.2.1 4093#64).trans ((cfg _).trans ((UserView.cfgAt_sameVARange s1 4093#64 0#64 (by decide)).trans cfg_eq))
  have after : memOf u = fun a => if a == 0x20ffc then 0xab#8 else memOf s1 a := by
    funext a
    unfold memOf
    rw [put, hm, Std.ExtHashMap.getD_insert]
    simp only [beq_iff_eq, eq_comm (a := a)]
  have hq2 := write_fixed inv hq u
  obtain ⟨t,ok2,put2⟩ := later_store (pa := 0x20ffd) ram mem mid hq2 c2 (by rw [after]; exact wrAdjacent) 0xcd#8
  obtain ⟨last,post,tr2⟩ := write_step witFp ha ram mem host wb hq2 mid ok2
  rw [put] at put2
  refine ⟨t,?_,put2,?_,?_,?_,?_,pre.trans post,?_⟩
  · rw [← a0] at ok
    rw [← a2] at ok2
    apply (store_completed ..).mpr
    rw [show ((List.range' 0 2).filter fun (i : Nat) => Forms.Sve.Mask.active 0x101#16 (64 : Nat) i) = [0,1] by decide]
    exact .cons ok (.cons ok2 (.nil _))
  · simp only [put2,Std.ExtHashMap.get?_eq_getElem?,Std.ExtHashMap.getElem?_insert] <;> rfl
  · exact wide_readback (last.1.1.2.2.2.2.1 _ |>.trans c0) (put2.trans (by rw [hm]))
  · exact wide_readback2 ((last.1.1.2.2.2.2.1 _).trans ((cfg _).trans ((UserView.cfgAt_sameVARange s1 4093#64 0#64 (by decide)).trans cfg_eq))) (put2.trans (by rw [hm]))
  · simp only [put2,Std.ExtHashMap.get?_eq_getElem?,Std.ExtHashMap.getElem?_insert] <;> rfl
  · rw [pre.eventDelta_append post,dataVATraceV3_append,tr,tr2]
    rfl

end IsaWitness.Chip.GB10.St1bRegistry.Pair
