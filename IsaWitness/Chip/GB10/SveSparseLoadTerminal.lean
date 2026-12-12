/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.CntbRegistryInv
import all IsaWitness.Chip.GB10.CntbRegistryReady
public import IsaWitness.Chip.GB10.SveLoadAbort
public import IsaWitness.Chip.GB10.SveFirstLoadFault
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

open IsaWitness.Std.UserView IsaWitness.Chip
public theorem first_load_terminal (cfg : ∀ va, cfgAt s va = cfgAt CntbRegistry.start va)
    (hm : s.mem = CntbRegistry.start.mem)
    (ha : s.regs.PSTATE.nRW = 0#1) (ram : DataMemoryBacked s) (mem : MemPremises s)
    (hI : ExecInvW [] s s) (hq : SveByteReadQ s 1 acc)
    (addr : Int → BitVec 64) (a0 : addr 0 = 4096#64)
    (zt : Fin 32) (d : BitVec 8) (src : BitVec 128)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    ∃ t, (load 1#16 zt 16 addr acc d src).run s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧ BttNotReset t.regs ∧ t.mem = s.mem ∧ EventsPrefix s t ∧
      dataVATraceV3 (eventDelta s t) = [] := by
  obtain ⟨t,bad,ep,bt⟩ := sve_load_abort cfg hm ha ram mem hI hq hI.1.1.1 latch matched
  rw [← a0] at bad
  have fault : (load 1#16 zt 16 addr acc d src).run s = .error (.User (.Error_ExceptionTaken ())) t :=
    (load_fault ..).mpr ⟨[], 0, [], s, by decide, .nil _, bad⟩
  obtain ⟨z,eq,rest⟩ := first_load_preserved cfg hm ha ram mem hI hq addr a0 zt d src
  rw [fault] at eq
  cases eq
  exact ⟨_,fault,ep,bt,rest⟩

public theorem sve_sparse_load_terminal (cfg : ∀ va, cfgAt s va = cfgAt CntbRegistry.start va) (hm : s.mem = CntbRegistry.start.mem)
    (ha : s.regs.PSTATE.nRW = 0#1) (ram : DataMemoryBacked s) (mem : MemPremises s)
    (hI : ExecInvW [] s s) (hq : SveByteReadQ s 1 acc)
    (addr : Int → BitVec 64) (a0 : addr 0 = 4094#64) (a2 : addr 2 = 4096#64)
    (zt : Fin 32) (d : BitVec 8) (src : BitVec 128)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    ∃ t, (load 0x25#16 zt 16 addr acc d src).run s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧ BttNotReset t.regs ∧ t.mem = s.mem ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [(some 4094, 1, false)] := by
  have cfg (va : BitVec 64) : cfgAt s va = cfgAt s1 va := (cfg va).trans (CntbRegistry.same_cfg va)
  have hm : s.mem = s1.mem := hm
  obtain ⟨host, wb, regime⟩ := sparse_controls cfg hm
  have c0 : cfgAt s 4094#64 = some wCfg :=
    (cfg _).trans ((UserView.cfgAt_sameVARange s1 4094#64 0#64 (by decide)).trans cfg_eq)
  have me : memOf s = memOf s1 := by unfold memOf; rw [hm]
  obtain ⟨v, u, ok, same, regs, _⟩ := sve_first_byte (pa := 0x20ffe) ram mem hI hq c0 (by rw [me]; exact mapped)
  obtain ⟨inv, pre, tr⟩ := read_step witFp ha ram mem host wb hq hI ok
  have c2 : cfgAt u 4096#64 = some wCfg :=
    (inv.1.1.2.2.2.2.1 4096#64).trans ((cfg _).trans ((UserView.cfgAt_sameVARange s1 4096#64 0#64 (by decide)).trans cfg_eq))
  have me' : memOf u = memOf s1 := by unfold memOf; rw [same, hm]
  obtain ⟨t, bad, kept, post, silent⟩ := next_byte_preserved ram mem ha inv (read_fixed hI hq u) c2 regime (by rw [me']; exact missing_clean)
  obtain ⟨z,err,ep,bt⟩ := sve_next_byte_terminal ram mem inv (read_fixed hI hq u) c2
    (by rw [me']; exact missing_clean) inv.1.1.1 (regs.symm ▸ latch) (regs.symm ▸ matched)
  rw [bad] at err
  cases err
  refine ⟨t, ?_, ep, bt, kept.trans same, pre.trans post, ?_⟩
  · rw [← a0] at ok
    rw [← a2] at bad
    apply (load_fault ..).mpr
    exact ⟨[0], 2, [5], u, by decide, .cons ok (.nil _), bad⟩
  · rw [pre.eventDelta_append post, dataVATraceV3_append, tr, silent, List.append_nil]
    rfl

end IsaWitness.Chip.GB10
