/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteFaultWalk
import all IsaWitness.Std.Cycle.Proof.Sve.S3BytePremises
import all IsaWitness.Std.Cycle.Proof.S3GapReadArgs
import all IsaWitness.Std.Cycle.Proof.S3MemStateFacts
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3TypedSingleBytes
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.Leak.Sve
set_option autoImplicit false
set_option maxHeartbeats 1200000

public theorem read_error_trace {W : Footprint} {sX u t : State} {n : Nat} {va : BitVec 64}
    {acc : AccessDescriptor} {e : Sail.Error exception}
    (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX)
    (hM : Mem.Store.MemPremises sX) (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (hI : ExecInvW W sX u) (hQ : SveByteReadQ u n acc)
    (err : Mem_read va n acc u = .error e t) :
    e = .User (.Error_ExceptionTaken ()) ∧ EventsPrefix u t ∧ dataVATraceV3 (eventDelta u t) = [] ∧
    ∃ c, InScopeV2 u va acc c ∧ ∃ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va n)) va).alts,
      t.mem = applyUpdate c.ee u.mem alt.update := by
  obtain ⟨c, scope⟩ := sveByteReadQ_scope hB hI hQ va
  have host' := (cfgAt_facts scope.cfg).choose_spec.regime
  have regime : c.regime = .Regime_EL20 :=
    Option.some.inj (host'.symm.trans (TypedMem.controls hB hI host).2.1)
  have hTy := hQ.2.1
  have width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := Or.inl hQ.1
  have quantity : Mem.Store.inQuantity16 va n := by rw [hQ.1]; exact byte_inQuantity va
  have noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by rw [hTy]; rfl
  have memory := memPremises_of_execInvW hB hI hM
  have hk : DataKind acc.acctype := .inr (.inr hTy)
  have little := bigEndian_false_of_execInvW hB hI _ (dataKind_notNV2 hk)
  obtain ⟨_, _, hw, hr, hat, hrc, hex, notOrdered, _⟩ := hQ
  have dataAcc : Mem.Store.DataLoadAccV2 acc := ⟨hk, hw, hr, hex, hat, hrc⟩
  have backed := quantityBacked_of_execInvW hB hI scope.cfg
    (dataKind_accessOf_fetch (IsAligned__1 va n) hk) width quantity
  have data : (Translate.accessOf acc (IsAligned__1 va n)).fetch = false := by
    unfold Translate.accessOf
    rcases dataAcc.data with kind | kind | kind <;> rw [kind] <;> rfl
  rcases Translate.Proof.dataTranslation_cases c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n)) va
    data with ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have readyChunks : ∀ selected ∈ (Translate.translate c (Translate.memOf u)
        (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ∀ i < n, ((Translate.applyUpdate c.ee u.mem selected.update).get? (pa + i)).isSome := by
      intro selected hmemAlt
      rw [singleton, List.mem_singleton] at hmemAlt
      subst selected
      exact ⟨pa, attrs, ng, gp, outcome,
        backed alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome⟩
    obtain ⟨value, final, completed, _⟩ :=
      Mem.Store.memRead2_quantitySingle_runV2 false scope dataAcc memory width quantity noHalves little
        (by intro ordered; rw [notOrdered] at ordered; cases ordered) readyChunks
    have sizeOK : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
      rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
    have hrun : Mem_read va n acc u = .ok value final := by
      rw [Mem_read.eq_def]
      simp only [sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind,
        Functor.map, EStateM.map, completed, Sail.BitVec.castWidth_eq]
    rw [hrun] at err
    cases err
  · obtain ⟨z, bad, pre, tr, upd⟩ :=
      read_quantity_abort hW ha64 hI scope regime dataAcc memory noHalves width quantity notOrdered faults
    change Mem_read va n acc u = _ at bad
    rw [err] at bad
    cases bad
    exact ⟨rfl, pre, tr, c, scope, upd⟩

public theorem write_error_trace {W : Footprint} {sX u t : State} {n : Nat} {va : BitVec 64}
    {acc : AccessDescriptor} {e : Sail.Error exception} {v : BitVec (n * 8)}
    (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX)
    (hM : Mem.Store.MemPremises sX) (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (hI : ExecInvW W sX u) (hQ : SveByteWriteQ u n acc)
    (err : Mem_set va n acc v u = .error e t) :
    e = .User (.Error_ExceptionTaken ()) ∧ EventsPrefix u t ∧ dataVATraceV3 (eventDelta u t) = [] ∧
    ∃ c, InScopeV2 u va acc c ∧ ∃ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va n)) va).alts,
      t.mem = applyUpdate c.ee u.mem alt.update := by
  obtain ⟨c, scope⟩ := sveByteWriteQ_scope hB hI hQ va
  have host' := (cfgAt_facts scope.cfg).choose_spec.regime
  have regime : c.regime = .Regime_EL20 :=
    Option.some.inj (host'.symm.trans (TypedMem.controls hB hI host).2.1)
  have hTy := hQ.2.1
  have width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := Or.inl hQ.1
  have quantity : Mem.Store.inQuantity16 va n := by rw [hQ.1]; exact byte_inQuantity va
  have noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by rw [hTy]; rfl
  have memory := memPremises_of_execInvW hB hI hM
  have hk : DataKind acc.acctype := .inr (.inr hTy)
  have little := bigEndian_false_of_execInvW hB hI _ (dataKind_notNV2 hk)
  obtain ⟨hQsize, _, hw, hr, hat, hrc, hex, aq, ap, rl, _⟩ := hQ
  have store : Mem.Store.StoreAccV2 acc := ⟨hk, hw, hr, hex, hat, aq, ap, rl, hrc⟩
  have backed := quantityBacked_of_execInvW hB hI scope.cfg
    (dataKind_accessOf_fetch (IsAligned__1 va n) hk) width quantity
  have notFetch : ∀ al, (Translate.accessOf acc al).fetch = false := by
    intro al
    unfold Translate.accessOf
    rcases store.gpr with kind | kind | kind <;> rw [kind] <;> rfl
  rcases Translate.Proof.dataTranslation_cases c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n)) va
    (notFetch _) with ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have chunks : ∀ selected ∈ (Translate.translate c (Translate.memOf u)
        (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 := by
      intro selected hmemAlt
      rw [singleton, List.mem_singleton] at hmemAlt
      subst selected
      exact ⟨pa, attrs, ng, gp, outcome,
        (backed alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome).1, (backed alt (by rw [singleton]; simp) pa attrs ng gp outcome).2.1⟩
    have aligned : Mem.Store.isAligned va n = true := by rw [hQsize]; exact Mem.Store.isAligned_one _
    have al : IsAligned__1 va n = true := by rw [hQsize]; exact Mem.Store.isAligned1_of va 1 (by decide) (Nat.mod_one _)
    obtain ⟨⟨⟩, final, completed, _⟩ := Mem.Store.memSet2_alignedTransfer_runV2 false false v
      scope store.gpr store.plain.2.1 memory width aligned quantity (by simp) little
      (by simpa only [al] using chunks) noHalves
    rw [Mem_set.eq_def, Sail.BitVec.castWidth_eq, completed] at err
    cases err
  · obtain ⟨z, bad, pre, tr, upd⟩ :=
      store_quantity_abort hW ha64 hI scope regime store memory noHalves width quantity little v faults
    change Mem_set va n acc v u = _ at bad
    rw [err] at bad
    cases bad
    exact ⟨rfl, pre, tr, c, scope, upd⟩

end IsaWitness.Std.Leak.Sve
