/- SPDX-License-Identifier: Apache-2.0 -/
module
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

private theorem sparse_controls (cfg : ∀ va, cfgAt s va = cfgAt s1 va) (hm : s.mem = s1.mem) :
    runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧ WBMap s ∧ wCfg.regime = .Regime_EL20 := by
  have regime : wCfg.regime = .Regime_EL20 :=
    Option.some.inj ((Translate.Proof.cfgAt_facts cfg_eq).choose_spec.regime.symm.trans host_sve)
  refine ⟨(Translate.Proof.cfgAt_facts ((cfg _).trans cfg_eq)).choose_spec.regime.trans
    (congrArg some regime), ?_, regime⟩
  have me : memOf s = memOf s1 := by unfold memOf; rw [hm]
  intro va c hc ac hf hw alt hal pa a ng gp ho
  rw [me] at hal
  exact mappedWB va c ((cfg _).symm.trans hc) ac hf hw alt hal pa a ng gp ho

private theorem sparse_load_run (cfg : ∀ va, cfgAt s va = cfgAt s1 va) (hm : s.mem = s1.mem)
    (ha : s.regs.PSTATE.nRW = 0#1) (ram : DataMemoryBacked s) (mem : MemPremises s)
    (hI : ExecInvW [] s s) (hq : SveByteReadQ s 1 acc)
    (addr : Int → BitVec 64) (a0 : addr 0 = 4094#64) (a2 : addr 2 = 4096#64)
    (zt : Fin 32) (d : BitVec 8) (src : BitVec 128) :
    ∃ t, (load 0x25#16 zt 16 addr acc d src).run s = .error (.User (.Error_ExceptionTaken ())) t ∧
      EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [(some 4094, 1, false)] := by
  obtain ⟨host, wb, regime⟩ := sparse_controls cfg hm
  have c0 : cfgAt s 4094#64 = some wCfg :=
    (cfg _).trans ((UserView.cfgAt_sameVARange s1 4094#64 0#64 (by decide)).trans cfg_eq)
  have me : memOf s = memOf s1 := by unfold memOf; rw [hm]
  obtain ⟨v, u, ok, same, _⟩ := sve_first_byte (pa := 0x20ffe) ram mem hI hq c0 (by rw [me]; exact mapped)
  obtain ⟨inv, pre, tr⟩ := read_step witFp ha ram mem host wb hq hI ok
  have c2 : cfgAt u 4096#64 = some wCfg :=
    (inv.1.1.2.2.2.2.1 4096#64).trans ((cfg _).trans ((UserView.cfgAt_sameVARange s1 4096#64 0#64 (by decide)).trans cfg_eq))
  have me' : memOf u = memOf s1 := by unfold memOf; rw [same, hm]
  obtain ⟨t, bad, post, silent⟩ := next_byte ram mem ha inv (read_fixed hI hq u) c2 regime (by rw [me']; exact missing)
  refine ⟨t, ?_, pre.trans post, ?_⟩
  · rw [← a0] at ok
    rw [← a2] at bad
    apply (load_fault ..).mpr
    exact ⟨[0], 2, [5], u, by decide, .cons ok (.nil _), bad⟩
  · rw [pre.eventDelta_append post, dataVATraceV3_append, tr, silent, List.append_nil]
    rfl
private theorem sparse_store_run (cfg : ∀ va, cfgAt s va = cfgAt s1 va) (hm : s.mem = s1.mem)
    (ha : s.regs.PSTATE.nRW = 0#1) (ram : DataMemoryBacked s) (mem : MemPremises s)
    (hI : ExecInvW [] s s) (hq : SveByteWriteQ s 1 acc)
    (addr : Int → BitVec 64) (a0 : addr 0 = 4094#64) (a2 : addr 2 = 4096#64) :
    ∃ t, (Forms.Sve.Bytes.store 0x25#16 0xab#128 8 16 addr acc).run s =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      s.mem.get? 0x20ffe = some 0#8 ∧ t.mem = s.mem.insert 0x20ffe 0xab#8 ∧
      t.mem.get? 0x20ffe = some 0xab#8 ∧
      EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [(some 4094, 1, true)] := by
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
  refine ⟨t, ?_, by rw [hm]; exact zeroBefore, kept.trans put, ?_, pre.trans post, ?_⟩
  · rw [← a0] at ok
    rw [← a2] at bad
    apply (store_fault ..).mpr
    exact ⟨[0], 2, [5], u, by decide, .cons ok (.nil _), bad⟩
  · rw [kept, put, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    rfl
  · rw [pre.eventDelta_append post, dataVATraceV3_append, tr, silent, List.append_nil]
    rfl

end IsaWitness.Chip.GB10
