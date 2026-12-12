/- SPDX-License-Identifier: Apache-2.0 -/
module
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

private theorem next_byte_preserved (ram : DataMemoryBacked s) (mem : MemPremises s)
    (ha : s.regs.PSTATE.nRW = 0#1) (inv : ExecInvW [] s u) (hq : SveByteReadQ u 1 acc)
    (hc : cfgAt u va = some c) (regime : c.regime = .Regime_EL20)
    (bad : (translate c (memOf u) readAccess va).alts.all
      (fun a => match a.outcome, a.update with | .fault .., none => true | _, _ => false) = true) :
    ∃ t, Mem_read va 1 acc u = .error (.User (.Error_ExceptionTaken ())) t ∧
      t.mem = u.mem ∧ EventsPrefix u t ∧ dataVATraceV3 (eventDelta u t) = [] := by
  obtain ⟨c', sc⟩ := sveByteReadQ_scope ram inv hq va
  have eq := Option.some.inj (sc.cfg.symm.trans hc)
  subst c'
  rw [← access_read (va := va) hq] at bad
  have faults : ∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va (↑(1 : Nat)))) va).alts,
      (∃ k l, alt.outcome = .fault k l) ∧ alt.update = none := by
    intro alt hal
    have h := List.all_eq_true.mp bad alt hal
    cases he : alt.outcome <;> cases hu : alt.update <;> rw [he, hu] at h <;>
      first | cases h; done | exact ⟨⟨_, _, rfl⟩, rfl⟩
  obtain ⟨_, k, hw, hr, hat, hrc, hex, ord, _⟩ := hq
  have data : DataLoadAccV2 acc := ⟨.inr (.inr k), hw, hr, hex, hat, hrc⟩
  obtain ⟨t, err, pre, silent, alt, hal, upd⟩ := read_quantity_abort witFp ha inv sc regime data
    (memPremises_of_execInvW ram inv mem) (by rw [k]; rfl) (.inl rfl) (byte_inQuantity va) ord
    (fun a h => (faults a h).1)
  rw [(faults alt hal).2] at upd
  exact ⟨t, err, upd, pre, silent⟩

private theorem missing_clean : (translate wCfg (memOf (st false)) readAccess 4096#64).alts.all
    (fun a => match a.outcome, a.update with | .fault .., none => true | _, _ => false) = true := by
  rw [memOf_st]
  decide +kernel

private theorem sparse_load_preserved (cfg : ∀ va, cfgAt s va = cfgAt s1 va) (hm : s.mem = s1.mem)
    (ha : s.regs.PSTATE.nRW = 0#1) (ram : DataMemoryBacked s) (mem : MemPremises s)
    (hI : ExecInvW [] s s) (hq : SveByteReadQ s 1 acc)
    (addr : Int → BitVec 64) (a0 : addr 0 = 4094#64) (a2 : addr 2 = 4096#64)
    (zt : Fin 32) (d : BitVec 8) (src : BitVec 128) :
    ∃ t, (load 0x25#16 zt 16 addr acc d src).run s = .error (.User (.Error_ExceptionTaken ())) t ∧
      t.mem = s.mem ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [(some 4094, 1, false)] := by
  obtain ⟨host, wb, regime⟩ := sparse_controls cfg hm
  have c0 : cfgAt s 4094#64 = some wCfg :=
    (cfg _).trans ((UserView.cfgAt_sameVARange s1 4094#64 0#64 (by decide)).trans cfg_eq)
  have me : memOf s = memOf s1 := by unfold memOf; rw [hm]
  obtain ⟨v, u, ok, same, _⟩ := sve_first_byte (pa := 0x20ffe) ram mem hI hq c0 (by rw [me]; exact mapped)
  obtain ⟨inv, pre, tr⟩ := read_step witFp ha ram mem host wb hq hI ok
  have c2 : cfgAt u 4096#64 = some wCfg :=
    (inv.1.1.2.2.2.2.1 4096#64).trans ((cfg _).trans ((UserView.cfgAt_sameVARange s1 4096#64 0#64 (by decide)).trans cfg_eq))
  have me' : memOf u = memOf s1 := by unfold memOf; rw [same, hm]
  obtain ⟨t, bad, kept, post, silent⟩ := next_byte_preserved ram mem ha inv (read_fixed hI hq u) c2 regime (by rw [me']; exact missing_clean)
  refine ⟨t, ?_, kept.trans same, pre.trans post, ?_⟩
  · rw [← a0] at ok
    rw [← a2] at bad
    apply (load_fault ..).mpr
    exact ⟨[0], 2, [5], u, by decide, .cons ok (.nil _), bad⟩
  · rw [pre.eventDelta_append post, dataVATraceV3_append, tr, silent, List.append_nil]
    rfl

end IsaWitness.Chip.GB10
