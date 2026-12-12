/- SPDX-License-Identifier: Apache-2.0 -/
module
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

private theorem access_read (h : SveByteReadQ u 1 acc) :
    accessOf acc (IsAligned__1 va (↑(1 : Nat))) = readAccess := by
  obtain ⟨_, k, hw, hr, _⟩ := h
  unfold accessOf
  rw [k, hw, hr, isAligned1_of va 1 (by decide) (Nat.mod_one _)]
  rfl

public theorem sve_first_byte {pa : Nat} (ram : DataMemoryBacked s) (mem : MemPremises s)
    (inv : ExecInvW [] s s) (hq : SveByteReadQ s 1 acc) (hc : cfgAt s va = some c)
    (ok : okResult (translate c (memOf s) readAccess va) = some (pa, none)) :
    ∃ v t, Mem_read va 1 acc s = .ok v t ∧ t.mem = s.mem ∧ t.regs = s.regs ∧ s.mem.get? pa = some v := by
  obtain ⟨c', sc⟩ := sveByteReadQ_scope ram inv hq va
  have eq := Option.some.inj (sc.cfg.symm.trans hc)
  subst c'
  rw [← access_read (va := va) hq] at ok
  obtain ⟨a, ng, gp, one⟩ := UserView.okResult_some ok
  obtain ⟨_, k, hw, hr, hat, hrc, hex, _, _⟩ := hq
  have hk : DataKind acc.acctype := .inr (.inr k)
  have data : DataLoadAccV2 acc := ⟨hk, hw, hr, hex, hat, hrc⟩
  have backed := quantityBacked_of_execInvW ram inv sc.cfg
    (dataKind_accessOf_fetch (IsAligned__1 va (↑(1 : Nat))) hk) (.inl rfl) (byte_inQuantity va)
  have little := bigEndian_false_of_execInvW ram inv _ (dataKind_notNV2 hk)
  have runs := memRead2_quantitySingle_runV2 false sc data mem (.inl rfl) (byte_inQuantity va)
    (by rw [k]; rfl) little (fun _ => isAligned1_of va 1 (by decide) (Nat.mod_one _)) (by
      intro alt ha
      have he := ha
      rw [one, List.mem_singleton] at he
      subst alt
      exact ⟨pa, a, ng, gp, rfl, backed _ ha pa a ng gp rfl⟩)
  obtain ⟨v, t, done, alt, ha, pa2, _, _, _, ho, regs, same, bytes, _⟩ := runs
  rw [one, List.mem_singleton] at ha
  subst alt
  cases ho
  have byte : s.mem.get? pa = some (v.extractLsb' (8 * 0) 8) := bytes 0 (by decide)
  refine ⟨v, t, ?_, same, regs, by simpa using byte⟩
  rw [Mem_read.eq_def]
  simp only [beq_self_eq_true, Bool.true_or, ArmFull.assert, PreSail.assert, ite_true, pure_bind,
    Functor.map, EStateM.map, done, Sail.BitVec.castWidth_eq]

private theorem next_byte (ram : DataMemoryBacked s) (mem : MemPremises s)
    (ha : s.regs.PSTATE.nRW = 0#1) (inv : ExecInvW [] s u) (hq : SveByteReadQ u 1 acc)
    (hc : cfgAt u va = some c) (regime : c.regime = .Regime_EL20)
    (bad : (translate c (memOf u) readAccess va).alts.all
      (fun a => match a.outcome with | .fault .. => true | _ => false) = true) :
    ∃ t, Mem_read va 1 acc u = .error (.User (.Error_ExceptionTaken ())) t ∧
      EventsPrefix u t ∧ dataVATraceV3 (eventDelta u t) = [] := by
  obtain ⟨c', sc⟩ := sveByteReadQ_scope ram inv hq va
  have eq := Option.some.inj (sc.cfg.symm.trans hc)
  subst c'
  rw [← access_read (va := va) hq] at bad
  obtain ⟨_, k, hw, hr, hat, hrc, hex, ord, _⟩ := hq
  have data : DataLoadAccV2 acc := ⟨.inr (.inr k), hw, hr, hex, hat, hrc⟩
  obtain ⟨t, err, pre, silent, _⟩ := read_quantity_abort witFp ha inv sc regime data
    (memPremises_of_execInvW ram inv mem) (by rw [k]; rfl) (.inl rfl) (byte_inQuantity va) ord (by
      intro alt hal
      have h := List.all_eq_true.mp bad alt hal
      cases he : alt.outcome <;> rw [he] at h
      · cases h
      · exact ⟨_, _, rfl⟩)
  exact ⟨t, err, pre, silent⟩
/-- The sparse mask selects lanes 0, 2 and 5. Only the first contributes a data VA. -/
public theorem sve_sparse_load_fault_sat :
    ∃ (s u t : State) (acc : AccessDescriptor) (v : BitVec 8),
      WriteFpOK [] ∧ s.regs.PSTATE.nRW = 0#1 ∧ DataMemoryBacked s ∧ MemPremises s ∧
      runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧ WBMap s ∧ ExecInvW [] s s ∧
      SveByteReadQ s 1 acc ∧ Mem_read 4094#64 1 acc s = .ok v u ∧
      Mem_read 4096#64 1 acc u = .error (.User (.Error_ExceptionTaken ())) t ∧
      (load 0x25#16 0 16 (fun i => BitVec.ofInt 64 (4094 + i)) acc 0#8 0#128).run s =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [(some 4094, 1, false)] := by
  have hq := sveByteReadQ_accSVEV2 s1 false true true dacc
  have c0 : cfgAt s1 4094#64 = some wCfg :=
    (UserView.cfgAt_sameVARange s1 4094#64 0#64 (by decide)).trans cfg_eq
  have ha : s1.regs.PSTATE.nRW = 0#1 := rfl
  obtain ⟨v, u, ok, same, _⟩ := sve_first_byte dataBacked memPremises s1_inv hq c0 mapped
  obtain ⟨inv, pre, tr⟩ := read_step witFp ha dataBacked memPremises host_sve mappedWB hq s1_inv ok
  have c2 : cfgAt u 4096#64 = some wCfg :=
    (inv.1.1.2.2.2.2.1 4096#64).trans ((UserView.cfgAt_sameVARange s1 4096#64 0#64 (by decide)).trans cfg_eq)
  have regime : wCfg.regime = .Regime_EL20 :=
    Option.some.inj ((Translate.Proof.cfgAt_facts c0).choose_spec.regime.symm.trans host_sve)
  have me : memOf u = memOf s1 := by unfold memOf; rw [same]
  obtain ⟨t, bad, post, silent⟩ := next_byte dataBacked memPremises ha inv
    (read_fixed s1_inv hq u) c2 regime (by rw [me]; exact missing)
  refine ⟨s1, u, t, _, v, witFp, ha, dataBacked, memPremises, host_sve, mappedWB, s1_inv, hq,
    ok, bad, ?_, pre.trans post, ?_⟩
  · apply (load_fault ..).mpr
    exact ⟨[0], 2, [5], u, by decide, .cons ok (.nil _), bad⟩
  · rw [pre.eventDelta_append post, dataVATraceV3_append, tr, silent, List.append_nil]
    rfl

end IsaWitness.Chip.GB10
