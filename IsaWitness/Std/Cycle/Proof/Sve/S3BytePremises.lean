/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteRead
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteCalls
public import IsaWitness.Std.Cycle.Proof.S3PartTaken
public import IsaWitness.Std.Cycle.Proof.S3GapReadArgs
public import IsaWitness.Std.Cycle.Proof.S3GapStoreArgs
import all IsaWitness.Std.Cycle.Proof.S3MemStateFacts
import all IsaWitness.Std.Cycle.Proof.S3GapReadArgs
import all IsaWitness.Std.Cycle.Proof.S3GapStoreArgs
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
import IsaWitness.Std.Arch.Memory.Internal.StorePair
import IsaWitness.Std.Arch.Memory.Internal.StoreOrd
import IsaWitness.Std.Arch.Memory.Internal.StoreUnaligned
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Translate

namespace IsaWitness.Std.Cycle.Proof

set_option autoImplicit false

public section
private theorem dataKind_notNV2 {acc : AccessDescriptor} (hTy : DataKind acc.acctype) :
    (acc.acctype == AccessType.AccessType_NV2) = false := by
  rcases hTy with h | h | h <;> rw [h] <;> rfl

private theorem dataKind_accessOf_fetch {acc : AccessDescriptor} (b : Bool) (hTy : DataKind acc.acctype) :
    (Translate.accessOf acc b).fetch = false := by
  unfold Translate.accessOf
  rcases hTy with h | h | h <;> rw [h] <;> rfl

private theorem wAccessOf_fetchV2 {acc : AccessDescriptor} (b : Bool) (hTy : DataKind acc.acctype) :
    (Translate.accessOf acc b).fetch = false :=
  dataKind_accessOf_fetch b hTy

private theorem byte_inQuantity (va : BitVec 64) : Mem.Store.inQuantity16 va 1 :=
  Mem.Store.inQuantity16_of_aligned (Or.inl rfl) (by rw [Mem.Store.isAligned, Nat.mod_one]; rfl)

/-- A completed single-quantity plain store keeps the tags: both completing branches of `memSet2_runOK2` end in a
`StorePost`, whose last field is `t.tags = u.tags`; the faulting branch returns `.error`. -/
theorem memSet2_tagsV2 {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Translate.Cfg} (scope : Translate.InScopeV2 u va acc c) (store : Mem.Store.StoreAccV2 acc)
    (memory : Mem.Store.MemPremises u)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : Mem.Store.inQuantity16 va n)
    (little : Translate.runVal (BigEndian acc.acctype) u = some false) (v : BitVec (n * 8))
    (ram : ∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56) :
    ∀ t, Mem_set__2 va n acc false false v u = .ok () t → t.tags = u.tags := by
  intro t ht
  have notFetch : ∀ al, (Translate.accessOf acc al).fetch = false := fun al => wAccessOf_fetchV2 al store.gpr
  rcases Translate.Proof.dataTranslation_cases c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n)) va
    (notFetch _) with ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have chunks : ∀ selected ∈ (Translate.translate c (Translate.memOf u)
        (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 := by
      intro selected member
      rw [singleton, List.mem_singleton] at member
      subst selected
      exact ⟨pa, attrs, ng, gp, outcome,
        ram alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome⟩
    cases aligned : Mem.Store.isAligned va n
    · have modelAligned := Mem.Store.isAligned1_false va n width aligned
      obtain ⟨⟨⟩, final, completed, post⟩ := Mem.Store.memSet2_unalignedQ_runV2 false v
        scope store memory width aligned quantity little (by simpa only [modelAligned] using chunks) noHalves
      rw [completed] at ht
      all_goals (cases ht; obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, htg⟩ := post; exact htg)
    · have modelAligned : IsAligned__1 va n = true :=
        Mem.Store.isAligned1_of va n (by omega)
          (by unfold Mem.Store.isAligned at aligned; simpa using aligned)
      obtain ⟨⟨⟩, final, completed, post⟩ := Mem.Store.memSet2_alignedTransfer_runV2 false false v
        scope store.gpr store.plain.2.1 memory width aligned quantity (by simp) little
        (by simpa only [modelAligned] using chunks) noHalves
      rw [completed] at ht
      all_goals (cases ht; obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, htg⟩ := post; exact htg)
  · obtain ⟨tE, hrun, -⟩ := memSet2_fault_entryV2 hW ha64 h scope store memory noHalves width quantity little v
      faults
    rw [hrun] at ht
    all_goals cases ht

/-- `memSet2_tagsV2` at the `.write` call (`Mem_set` is `Mem_set__2 … false false`). -/
theorem memSet_tagsV2 {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Translate.Cfg} (scope : Translate.InScopeV2 u va acc c) (store : Mem.Store.StoreAccV2 acc)
    (memory : Mem.Store.MemPremises u)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : Mem.Store.inQuantity16 va n)
    (little : Translate.runVal (BigEndian acc.acctype) u = some false) (v : BitVec (n * 8))
    (ram : ∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56) :
    ∀ t, Mem_set va n acc v u = .ok () t → t.tags = u.tags := by
  rw [Mem_set.eq_def]
  exact memSet2_tagsV2 hW ha64 h scope store memory noHalves width quantity little _ ram

/-- **The SVE byte write premise**: at a byte write the SVE clause admits, `MemWritePremiseV2` holds (its
in-quantity disjunct). -/
theorem memWritePremiseV2_of_sveByteWriteQ {W : Footprint} (hW : WriteFpOK W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} (v : BitVec (n * 8)) (hQ : SveByteWriteQ u n acc) :
    MemWritePremiseV2 u va n acc v := by
  obtain ⟨c, hSc⟩ := sveByteWriteQ_scope hB hI hQ va
  obtain ⟨rfl, hTy, hWr, hRd, hAt, hRcw, hEx, hAq, hAp, hRl, -⟩ := hQ
  have hKind : DataKind acc.acctype := Or.inr (Or.inr hTy)
  have hIn := byte_inQuantity va
  have hNH : (acc.acctype == .AccessType_ASIMD && 1 == 16 && IsAligned__1 va 8) = false := by rw [hTy]; rfl
  have hSt : Mem.Store.StoreAccV2 acc := ⟨hKind, hWr, hRd, ⟨hEx, hAt, hAq, hAp, hRl, hRcw⟩⟩
  have hMu := memPremises_of_execInvW hB hI hM
  have hL := bigEndian_false_of_execInvW hB hI _ (dataKind_notNV2 hKind)
  have hRam : ∀ alt ∈ (Translate.translate c (Translate.memOf u)
      (Translate.accessOf acc (IsAligned__1 va 1)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < 1, Translate.isMMIO (pa + i) = false) ∧ pa + 1 ≤ 2 ^ 56 := by
    intro alt halt pa attrs ng gp hok
    obtain ⟨h1, h2, -⟩ := quantityBacked_of_execInvW hB hI hSc.cfg (dataKind_accessOf_fetch _ hKind) (Or.inl rfl)
      hIn alt halt pa attrs ng gp hok
    exact ⟨h1, h2⟩
  exact Or.inr ⟨c, hSc, hSt, hMu, hNH, Or.inl rfl, hIn, hL, hRam,
    memSet_tagsV2 hW ha64 hI hSc hSt hMu hNH (Or.inl rfl) hIn hL v hRam⟩

/-- `memRead_runOK2_of_premise` from the V2 premise. -/
theorem memRead_runOK2_of_premiseV2 {W : Footprint} (hW : WriteFpOK W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} (hP : MemReadPremiseV2 u va n acc) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (Mem_read va n acc u) := by
  rcases hP with hP | ⟨c, hScope, hNoH, hWth, hData, hNoOrd, hQ, hMem, hLit, hBack⟩
  · exact memRead_runOK2_of_premise hW ha64 hI hP
  · exact runOK2_mono_exc (fun _ => excTakenDone_of_readAbortDone)
      (memRead_runOK2NTV2 hW ha64 hI hScope hNoH hWth hData hNoOrd hQ hMem hLit hBack)

/-- `memWrite_runOK2_of_premise` from the V2 premise. -/
theorem memWrite_runOK2_of_premiseV2 {W : Footprint} (hW : WriteFpOK W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {v : BitVec (n * 8)}
    (hP : MemWritePremiseV2 u va n acc v) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (Mem_set va n acc v u) := by
  rcases hP with hP | ⟨c, hSc, hSt, hM, hNH, hWth, hQ, hL, hRam, hT⟩
  · exact memWrite_runOK2_of_premise hW ha64 hB hI hP
  · exact runOK2_mono_exc (fun _ => excTakenDone_of_readAbortDone)
      (memSet_runOK2V2 hW ha64 hB hI hSc hSt hM hNH hWth hQ hL v hRam hT)

/-- Under the invariant, an SVE byte store with the any-mode descriptor has its V2 write premise. -/
theorem memWritePremiseV2_accSVEV2 {W : Footprint} (hW : WriteFpOK W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u) (va : BitVec 64)
    (v : BitVec (1 * 8)) (nontemporal contiguous tagchecked : Bool) (D : AccessDescriptor) :
    MemWritePremiseV2 u va 1 (Mem.accSVEV2 .MemOp_STORE nontemporal contiguous tagchecked D u.regs) v :=
  memWritePremiseV2_of_sveByteWriteQ hW ha64 hB hM hI v (sveByteWriteQ_accSVEV2 u nontemporal contiguous tagchecked D)

end

end IsaWitness.Std.Cycle.Proof
