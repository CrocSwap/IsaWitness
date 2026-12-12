/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bByteTrace
public import IsaWitness.Chip.GB10.SveNextStoreTerminal
public import IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.CntbRegistryInv
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.SveCrossFaultSat
import all IsaWitness.Chip.GB10.WBMapSat
import all IsaWitness.Chip.GB10.SveCrossMapping
import all IsaWitness.Chip.GB10.SveStoreMapping
import all IsaWitness.Chip.GB10.SveStoreFaultSat
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
import all IsaWitness.Std.Cycle.Proof.Sve.S3BytePremises
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Arch.Memory.Defs.StoreStmt
import all IsaWitness.Std.Kit.Translate.Internal.View
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Arch.Fetch.FetchReadAgree
import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Leak
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Chip.GB10.S3StoreOkSat IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
open IsaWitness.Std.UserView IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
open IsaWitness.Std.Leak.Sve IsaWitness.Std.Forms.Sve.Bytes

/-- Lanes 0, 2 and 5 are enabled. The first byte persists when lane 2
faults. The terminal facts refer to the same state as the trace. -/
public theorem sve_late_write_trace {s : State} {acc : AccessDescriptor}
    (cfg : ∀ va, cfgAt s va = cfgAt CntbRegistry.start va)
    (wb : WBMap s) {c : Translate.Cfg} (hc : cfgAt s 4094#64 = some c)
    (mapped : okResult (translate c (memOf s)
      {fetch := false, read := false, write := true, aligned := true} 4094#64) = some (0x20ffe,none))
    (missing : (translate c (fun a => if a == 0x20ffe then 0xab#8 else memOf s a)
      {fetch := false, read := false, write := true, aligned := true} 4096#64).alts.all
        (fun a => match a.outcome,a.update with | .fault ..,none => true | _,_ => false) = true)
    (zero : s.mem.get? 0x20ffe = some 0#8)
    (ha : s.regs.PSTATE.nRW = 0#1) (ram : DataMemoryBacked s) (mem : MemPremises s)
    (hI : ExecInvW [] s s) (hq : SveByteWriteQ s 1 acc)
    (addr : Int → BitVec 64) (a0 : addr 0 = 4094#64) (a2 : addr 2 = 4096#64)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    ∃ t, (Forms.Sve.Bytes.store 0x25#16 0xab#128 8 16 addr acc).run s =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧ BttNotReset t.regs ∧
      s.mem.get? 0x20ffe = some 0#8 ∧ t.mem = s.mem.insert 0x20ffe 0xab#8 ∧
      t.mem.get? 0x20ffe = some 0xab#8 ∧
      SveAbortTrace 4096#64 acc s.regs t ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [(some 4094, 1, true)] := by
  have base (va : BitVec 64) := (cfg va).trans (CntbRegistry.same_cfg va)
  have regime : wCfg.regime = .Regime_EL20 :=
    Option.some.inj ((Translate.Proof.cfgAt_facts cfg_eq).choose_spec.regime.symm.trans host_sve)
  have host := (Translate.Proof.cfgAt_facts ((base _).trans cfg_eq)).choose_spec.regime.trans
    (congrArg some regime)
  have c0 : cfgAt s 4094#64 = some wCfg :=
    (base _).trans ((UserView.cfgAt_sameVARange s1 4094#64 0#64 (by decide)).trans cfg_eq)
  have eq : c = wCfg := Option.some.inj (hc.symm.trans c0)
  subst c
  obtain ⟨u, ok, put⟩ := first_store (pa := 0x20ffe) ram mem hI hq c0 mapped 0xab#8
  obtain ⟨inv, pre, tr⟩ := write_step witFp ha ram mem host wb hq hI ok
  have regs : u.regs = s.regs := inv.2
  have c2 : cfgAt u 4096#64 = some wCfg :=
    (inv.1.1.2.2.2.2.1 4096#64).trans ((base _).trans
      ((UserView.cfgAt_sameVARange s1 4096#64 0#64 (by decide)).trans cfg_eq))
  have after : memOf u = fun a => if a == 0x20ffe then 0xab#8 else memOf s a := by
    funext a
    unfold memOf
    rw [put, Std.ExtHashMap.getD_insert]
    simp only [beq_iff_eq, eq_comm (a := a)]
  obtain ⟨t,bad,epilogue,btt⟩ := sve_next_store_terminal ram mem ha inv
    (write_fixed hI hq u) c2 regime 0#8 (by rw [after]; exact missing)
    (Decode.cycleExecReady_sameRegs regs phase) (by rw [regs]; exact latch)
    (by rw [regs]; exact matched)
  obtain ⟨z,prior,post,silent,kept⟩ := next_store ram mem ha inv
    (write_fixed hI hq u) c2 regime 0#8 (by rw [after]; exact missing)
  rw [bad] at prior
  cases prior
  have trace := (st1b_byte_trace ram mem inv (write_fixed hI hq u)
    (by rw [regs]; exact latch) (by rw [regs]; exact matched) bad).2
  rw [regs] at trace
  refine ⟨t,?_,epilogue,btt,zero,kept.trans put,?_,trace,pre.trans post,?_⟩
  · rw [← a0] at ok
    rw [← a2] at bad
    apply (store_fault ..).mpr
    exact ⟨[0], 2, [5], u, by decide, .cons ok (.nil _), bad⟩
  · rw [kept,put,Std.ExtHashMap.get?_eq_getElem?,Std.ExtHashMap.getElem?_insert]
    rfl
  · rw [pre.eventDelta_append post,dataVATraceV3_append,tr,silent,List.append_nil]
    rfl

end IsaWitness.Chip.GB10
