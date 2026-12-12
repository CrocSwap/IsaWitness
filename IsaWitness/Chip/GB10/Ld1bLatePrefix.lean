/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLateReadTerminal
public import IsaWitness.Chip.GB10.Ld1bByteTrace
import all IsaWitness.Std.Base.Memory.Call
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
/-- Lane 0 reads the mapped byte. Lane 2 enters the abort with the
original vector bank, independently of the destination and scratch data. -/
public theorem ld1b_late_prefix (cfg : ∀ va, cfgAt s va = cfgAt CntbRegistry.start va)
    (wb : WBMap s) (hc : cfgAt s 4094#64 = some c)
    (first : okResult (translate c (memOf s)
      {fetch := false, read := true, write := false, aligned := true} 4094#64) = some (0x20ffe,none))
    (missing : (translate c (memOf s)
      {fetch := false, read := true, write := false, aligned := true} 4096#64).alts.all
        (fun a => match a.outcome,a.update with | .fault ..,none => true | _,_ => false) = true)
    (ha : s.regs.PSTATE.nRW = 0#1) (ram : DataMemoryBacked s) (mem : MemPremises s)
    (hI : ExecInvW [] s s) (hq : SveByteReadQ s 1 acc)
    (addr : Int → BitVec 64) (a0 : addr 0 = 4094#64) (a2 : addr 2 = 4096#64)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    ∃ v u t, Mem_read 4094#64 1 acc s = .ok v u ∧ s.mem.get? 0x20ffe = some v ∧
      u.regs = s.regs ∧ u.mem = s.mem ∧
      Mem_read 4096#64 1 acc u = .error (.User (.Error_ExceptionTaken ())) t ∧
      SveAbortTrace 4096#64 acc s.regs t ∧
      (∃ (fault : FaultRecord) (before : State), before.regs._Z = s.regs._Z ∧
        AArch64_Abort 4096#64 fault before = .error (.User (.Error_ExceptionTaken ())) t) ∧
      (∀ (zt : Fin 32) (d : BitVec 8) (src : BitVec 128), (load 0x25#16 zt 16 addr acc d src).run s = .error (.User (.Error_ExceptionTaken ())) t) ∧
      CycleEpilogueReady t ∧ BttNotReset t.regs ∧ t.mem = s.mem ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [(some 4094, 1, false)] := by
  obtain ⟨terminal,ran,ep,bt,rest⟩ := sve_late_read_terminal cfg wb hc first missing ha ram mem hI hq
    addr a0 a2 0 0 0 latch matched
  have cfg (va : BitVec 64) : cfgAt s va = cfgAt s1 va := (cfg va).trans (CntbRegistry.same_cfg va)
  have regime : wCfg.regime = .Regime_EL20 :=
    Option.some.inj ((Translate.Proof.cfgAt_facts cfg_eq).choose_spec.regime.symm.trans host_sve)
  have host := (Translate.Proof.cfgAt_facts ((cfg _).trans cfg_eq)).choose_spec.regime.trans
    (congrArg some regime)
  have c0 : cfgAt s 4094#64 = some wCfg :=
    (cfg _).trans ((UserView.cfgAt_sameVARange s1 4094#64 0#64 (by decide)).trans cfg_eq)
  have eq : c = wCfg := Option.some.inj (hc.symm.trans c0)
  subst c
  obtain ⟨v, u, ok, same, regs, value⟩ := sve_first_byte (pa := 0x20ffe) ram mem hI hq c0 first
  obtain ⟨inv, pre, tr⟩ := read_step witFp ha ram mem host wb hq hI ok
  have c2 : cfgAt u 4096#64 = some wCfg :=
    (inv.1.1.2.2.2.2.1 4096#64).trans ((cfg _).trans ((UserView.cfgAt_sameVARange s1 4096#64 0#64 (by decide)).trans cfg_eq))
  have me' : memOf u = memOf s := by unfold memOf; rw [same]
  obtain ⟨t, bad, kept, post, silent⟩ := next_byte_preserved ram mem ha inv (read_fixed hI hq u) c2 regime (by rw [me']; exact missing)
  have allRuns (zt : Fin 32) (d : BitVec 8) (src : BitVec 128) :
      (load 0x25#16 zt 16 addr acc d src).run s = .error (.User (.Error_ExceptionTaken ())) t := by
    rw [← a0] at ok
    rw [← a2] at bad
    exact (load_fault ..).mpr ⟨[0],2,[5],u,by decide,.cons ok (.nil _),bad⟩
  cases ran.symm.trans (allRuns 0 0 0)
  rcases ld1b_byte_trace ram mem inv (read_fixed hI hq u) (regs.symm ▸ latch)
      (regs.symm ▸ matched) 4096#64 with ⟨_,_,good,_⟩ | ⟨_,err,trace⟩
  · cases bad.symm.trans good
  cases bad.symm.trans err
  rw [regs] at trace
  refine ⟨v,u,_,ok,value,regs,same,bad,trace,?_,allRuns,ep,bt,rest⟩
  obtain ⟨fault,before,_,_,_,_,hr,_,_,abort,_⟩ := trace
  exact ⟨fault,before,by rw [hr],abort⟩

end IsaWitness.Chip.GB10
