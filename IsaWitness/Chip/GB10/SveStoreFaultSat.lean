/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.SveStoreMapping
import all IsaWitness.Chip.GB10.SveCrossMapping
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

private theorem access_write (h : SveByteWriteQ u 1 acc) :
    accessOf acc true = wrAccess := by
  obtain ⟨_, k, hw, hr, _⟩ := h
  unfold accessOf
  rw [k, hw, hr]
  rfl

private theorem first_store {pa : Nat} (ram : DataMemoryBacked s) (mem : MemPremises s)
    (inv : ExecInvW [] s s) (hq : SveByteWriteQ s 1 acc) (hc : cfgAt s va = some c)
    (ok : okResult (translate c (memOf s) wrAccess va) = some (pa, none)) (v : BitVec 8) :
    ∃ t, Mem_set va 1 acc v s = .ok () t ∧ t.mem = s.mem.insert pa v := by
  obtain ⟨c', sc⟩ := sveByteWriteQ_scope ram inv hq va
  have eq := Option.some.inj (sc.cfg.symm.trans hc)
  subst c'
  rw [← access_write hq] at ok
  obtain ⟨a, ng, gp, one⟩ := UserView.okResult_some ok
  obtain ⟨_, k, _, _, hat, _⟩ := hq
  have hk : DataKind acc.acctype := .inr (.inr k)
  have backed := quantityBacked_of_execInvW ram inv sc.cfg
    (dataKind_accessOf_fetch true hk) (.inl rfl) (byte_inQuantity va)
  have little := bigEndian_false_of_execInvW ram inv _ (dataKind_notNV2 hk)
  have runs := memSet2_alignedTransfer_runV2 (n := 1) false false v sc hk hat mem (.inl rfl)
    (isAligned_one _) (byte_inQuantity va) (by simp) little (by
      intro alt ha
      have he := ha
      rw [one, List.mem_singleton] at he
      subst alt
      have b := backed _ ha pa a ng gp rfl
      exact ⟨pa, a, ng, gp, rfl, b.1, b.2.1⟩) (by rw [k]; rfl)
  obtain ⟨⟨⟩, t, done, alt, ha, pa2, _, _, _, ho, _, same, _⟩ := runs
  rw [one, List.mem_singleton] at ha
  subst alt
  cases ho
  refine ⟨t, ?_, ?_⟩
  · rw [Mem_set.eq_def, Sail.BitVec.castWidth_eq, done]
  · change t.mem = s.mem.insert pa (v.extractLsb' 0 8) at same
    simpa using same

private theorem next_store (ram : DataMemoryBacked s) (mem : MemPremises s)
    (ha : s.regs.PSTATE.nRW = 0#1) (inv : ExecInvW [] s u) (hq : SveByteWriteQ u 1 acc)
    (hc : cfgAt u va = some c) (regime : c.regime = .Regime_EL20) (v : BitVec 8)
    (bad : (translate c (memOf u) wrAccess va).alts.all
      (fun a => match a.outcome, a.update with | .fault .., none => true | _, _ => false) = true) :
    ∃ t, Mem_set va 1 acc v u = .error (.User (.Error_ExceptionTaken ())) t ∧
      EventsPrefix u t ∧ dataVATraceV3 (eventDelta u t) = [] ∧ t.mem = u.mem := by
  obtain ⟨c', sc⟩ := sveByteWriteQ_scope ram inv hq va
  have eq := Option.some.inj (sc.cfg.symm.trans hc)
  subst c'
  have al : accessOf acc (IsAligned__1 va (↑(1 : Nat))) = wrAccess := by
    rw [isAligned1_of va 1 (by decide) (Nat.mod_one _), access_write hq]
  rw [← al] at bad
  have faults : ∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va (↑(1 : Nat)))) va).alts,
      (∃ k l, alt.outcome = .fault k l) ∧ alt.update = none := by
    intro alt hal
    have h := List.all_eq_true.mp bad alt hal
    cases he : alt.outcome <;> cases hu : alt.update <;> rw [he, hu] at h <;>
      first | cases h; done | exact ⟨⟨_, _, rfl⟩, rfl⟩
  obtain ⟨_, k, hw, hr, hat, hrc, hex, aq, ap, rl, _⟩ := hq
  have data : StoreAccV2 acc := ⟨.inr (.inr k), hw, hr, hex, hat, aq, ap, rl, hrc⟩
  have little := bigEndian_false_of_execInvW ram inv _ (dataKind_notNV2 data.gpr)
  obtain ⟨t, err, pre, silent, alt, hal, upd⟩ := store_quantity_abort (n := 1) witFp ha inv sc regime data
    (memPremises_of_execInvW ram inv mem) (by rw [k]; rfl) (.inl rfl) (byte_inQuantity va) little v
    (fun a h => (faults a h).1)
  rw [(faults alt hal).2] at upd
  exact ⟨t, err, pre, silent, upd⟩
/-- Lane zero changes a byte, lane two faults and the exception retains the write. -/
public theorem sve_sparse_store_fault_sat :
    ∃ (s u t : State) (acc : AccessDescriptor),
      WriteFpOK [] ∧ s.regs.PSTATE.nRW = 0#1 ∧ DataMemoryBacked s ∧ MemPremises s ∧
      runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧ WBMap s ∧ ExecInvW [] s s ∧
      SveByteWriteQ s 1 acc ∧ Mem_set 4094#64 1 acc 0xab#8 s = .ok () u ∧
      Mem_set 4096#64 1 acc 0#8 u = .error (.User (.Error_ExceptionTaken ())) t ∧
      (Forms.Sve.Bytes.store 0x25#16 0xab#128 8 16 (fun i => BitVec.ofInt 64 (4094 + i)) acc).run s =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      s.mem.get? 0x20ffe = some 0#8 ∧ u.mem = s.mem.insert 0x20ffe 0xab#8 ∧
      t.mem = u.mem ∧ t.mem.get? 0x20ffe = some 0xab#8 ∧
      EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [(some 4094, 1, true)] := by
  have hq := sveByteWriteQ_accSVEV2 s1 false true true dacc
  have c0 : cfgAt s1 4094#64 = some wCfg :=
    (UserView.cfgAt_sameVARange s1 4094#64 0#64 (by decide)).trans cfg_eq
  have ha : s1.regs.PSTATE.nRW = 0#1 := rfl
  obtain ⟨u, ok, put⟩ := first_store dataBacked memPremises s1_inv hq c0 wrMapped 0xab#8
  obtain ⟨inv, pre, tr⟩ := write_step witFp ha dataBacked memPremises host_sve mappedWB hq s1_inv ok
  have c2 : cfgAt u 4096#64 = some wCfg :=
    (inv.1.1.2.2.2.2.1 4096#64).trans ((UserView.cfgAt_sameVARange s1 4096#64 0#64 (by decide)).trans cfg_eq)
  have regime : wCfg.regime = .Regime_EL20 :=
    Option.some.inj ((Translate.Proof.cfgAt_facts c0).choose_spec.regime.symm.trans host_sve)
  have me : memOf u = fun a => if a == 0x20ffe then 0xab#8 else memOf s1 a := by
    funext a
    unfold memOf
    rw [put, Std.ExtHashMap.getD_insert]
    simp only [beq_iff_eq, eq_comm (a := a)]
  obtain ⟨t, bad, post, silent, kept⟩ := next_store dataBacked memPremises ha inv
    (write_fixed s1_inv hq u) c2 regime 0#8 (by rw [me]; exact wrMissing)
  refine ⟨s1, u, t, _, witFp, ha, dataBacked, memPremises, host_sve, mappedWB, s1_inv, hq,
    ok, bad, ?_, zeroBefore, put, kept, ?_, pre.trans post, ?_⟩
  · apply (store_fault ..).mpr
    exact ⟨[0], 2, [5], u, by decide, .cons ok (.nil _), bad⟩
  · rw [kept, put, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    rfl
  · rw [pre.eventDelta_append post, dataVATraceV3_append, tr, silent, List.append_nil]
    rfl

end IsaWitness.Chip.GB10
