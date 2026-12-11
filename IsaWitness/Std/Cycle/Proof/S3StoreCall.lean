/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
public import IsaWitness.Std.Cycle.Proof.S3WriteStore
import IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryStoreTerminal
import IsaWitness.Std.Arch.Memory.Internal.StoreUnaligned
import IsaWitness.Std.Arch.Memory.Internal.StoreOrd
import IsaWitness.Std.Arch.Memory.Internal.StorePair
import IsaWitness.Std.Arch.Translate.Internal.PropsAddr
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
import IsaWitness.Std.Arch.Memory.Internal.StorePairU
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PairQuantity

/-!
# S3 write side: the store call obligation

The write-kind counterpart of `memRead_runOK2`. At a call state `u` of the instruction started at `sX`
(`ExecInvW W sX u`), a single-quantity plain data store (`Mem_set`) whose successful alternatives are backed and
non-MMIO either completes, keeping `ExecInvW W sX`, or takes a data abort into `ReadAbortDone W sX` (the abort
continuation `readAbort_entry` serves any data access). The completed half uses `execInvW_storePost`; its page
condition follows from the quantity premise and P9 (`offsetKept`). Tags of a completed store are a premise, as in
the read obligation (`StorePost` does not state them).

Every plain store kind runs `Mem_set__2`: `Mem_set` and `Mem_set__1` (write, writeP) fix `highestAddressfirst :=
false` and cast the value. The obligations are stated for `Mem_set__2 … pair false`: the single quantity
(`pair = false`) and the pair inside one 16-byte quantity (`pair = true`, GPR, 8 or 16 bytes, which covers both the
half-aligned and the unaligned pair). The pair crossing a quantity boundary is not covered here.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Mem IsaWitness.Std.Regime

namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false

public section

/-- **A quantity store stays in one 4 KiB page.** The output address keeps the VA's offset within the granule
(P9, granules at least 4 KiB), and the bytes `va .. va+n-1` lie in one aligned 16-byte quantity. -/
theorem storePage_of_quantity {c : Translate.Cfg} {m : Translate.PhysMem} {acc : Translate.Access}
    {va : BitVec 64} {n : Nat} (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (quantity : Mem.Store.inQuantity16 va n) :
    ∀ alt ∈ (Translate.translate c m acc va).alts, ∀ pa attrs nG gp,
      alt.outcome = .ok pa attrs nG gp → ∀ i < n, (pa + i) / 4096 = pa / 4096 := by
  intro alt member pa attrs nG gp outcome i hi
  have kept := Translate.offsetKept c m acc va alt pa attrs nG gp member outcome
  have inQ := Mem.Store.inQuantity16_toNat quantity (by omega) (by omega)
  have dvd : 4096 ∣ 2 ^ Translate.granuleBits c.tgx := by
    have h := Nat.pow_dvd_pow 2 (Translate.granuleBits_ge c.tgx)
    simpa using h
  have off : pa % 4096 = va.toNat % 4096 := by
    rw [← Nat.mod_mod_of_dvd pa dvd, kept, Nat.mod_mod_of_dvd _ dvd]
  have low : va.toNat % 4096 % 16 = va.toNat % 16 := Nat.mod_mod_of_dvd _ (by decide)
  omega

/-- **A pair store's post keeps `ExecInvW`.** As `execInvW_storePost`, for the pair post (one translation, both
halves written at `pa`). -/
theorem execInvW_pairPost {W : Footprint} {sX s s' : State} (hB : DataMemoryBacked sX) (hI : ExecInvW W sX s)
    {va : BitVec 64} {c : Translate.Cfg} {acc : Translate.Access} (hcfg : Translate.cfgAt s va = some c)
    (hf : acc.fetch = false) (hw : acc.write = true) {n : Nat} {v : BitVec (8 * n)}
    (hpage : ∀ alt ∈ (Translate.translate c (Translate.memOf s) acc va).alts, ∀ pa attrs nG gp,
      alt.outcome = .ok pa attrs nG gp → ∀ i < n, (pa + i) / 4096 = pa / 4096)
    (hpost : Mem.Store.PairPost s (Translate.translate c (Translate.memOf s) acc va) c.ee n v s')
    (htags : s'.tags = s.tags) :
    ExecInvW W sX s' := by
  obtain ⟨alt, halt, pa, attrs, nG, gp, hok, hr, hmem, -⟩ := hpost
  obtain ⟨hEI, hres⟩ := execInvW_iff.1 hI
  obtain ⟨hEW, hA⟩ := execInv_iff.1 hEI
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := execW_iff.1 hEW
  have hcfgX : Translate.cfgAt sX va = some c := (h5 va).symm.trans hcfg
  let mid : State := { s with mem := Translate.applyUpdate c.ee s.mem alt.update }
  have hmid : TakenInv sX mid := by
    cases hu : alt.update with
    | none => exact takenInv_congr (e := s) (by simp [mid, hu, Translate.applyUpdate]) rfl h6
    | some upd => exact takenInv_update_at h6 hcfgX halt hu rfl (by simp [mid, hu])
  obtain ⟨alt0, h0, ho0⟩ := (takenInv_translate h6 hcfgX acc).2 alt halt pa attrs nG gp hok
  have hInv : TakenInv sX s' :=
    takenInv_store hB hmid hcfgX hf hw h0 ho0 v (hpage alt halt pa attrs nG gp hok) htags hmem
  exact execInvW_iff.2 ⟨execInv_iff.2 ⟨execW_iff.2 ⟨UserView.Decode.cycleExecReady_sameRegs hr h1, hr ▸ h2,
    hr ▸ h3, hr ▸ h4, fun va' => (Translate.Proof.cfgAt_regs_only s s' va' hr).trans (h5 va'), hInv⟩, hr ▸ hA⟩,
    hr ▸ hres⟩

/-- **The store data-abort kind.** At a call state `u`, a single-quantity plain data store (`Mem_set__2 … false
false`) whose translation faults takes the data abort, ending in `ReadAbortDone W sX`. -/
theorem memSet2_fault_entry {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Translate.Cfg}
    (scope : Translate.InScope u va acc c) (store : Mem.Store.StoreAcc acc) (memory : Mem.Store.MemPremises u)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : Mem.Store.inQuantity16 va n)
    (little : Translate.runVal (BigEndian acc.acctype) u = some false) (v : BitVec (n * 8))
    (faults : ∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
      ∃ kind level, alt.outcome = .fault kind level) :
    ∃ tE, Mem_set__2 va n acc false false v u = .error (.User (.Error_ExceptionTaken ())) tE ∧
      ReadAbortDone W sX tE := by
  have data : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases store.gpr with k | k <;> rw [k] <;> rfl
  exact Translate.Proof.memSet2_data_quantity_fault_taken_with_terminal scope store memory noHalves
    v false width quantity little
    (Translate.Proof.translateData_fault_taken_mem scope store.gpr (IsAligned__1 va n) faults
      (readAbort_entry hW ha64 h (IsAligned__1 va n) scope data))

/-- **The single store call obligation.** At a call state `u` (`ExecInvW W sX u`), a single-quantity plain data
store (`Mem_set__2 … false false`) with backed, non-MMIO success alternatives either completes keeping
`ExecInvW W sX`, or takes a data abort into `ReadAbortDone W sX`. The tags of a completed store are a premise. -/
theorem memSet2_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hB : DataMemoryBacked sX) (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Translate.Cfg} (scope : Translate.InScope u va acc c) (store : Mem.Store.StoreAcc acc)
    (memory : Mem.Store.MemPremises u)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : Mem.Store.inQuantity16 va n)
    (little : Translate.runVal (BigEndian acc.acctype) u = some false) (v : BitVec (n * 8))
    (ram : ∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (htags : ∀ t, Mem_set__2 va n acc false false v u = .ok () t → t.tags = u.tags) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_set__2 va n acc false false v u) := by
  have notFetch : ∀ al, (Translate.accessOf acc al).fetch = false := by
    intro al
    unfold Translate.accessOf
    rcases store.gpr with kind | kind <;> rw [kind] <;> rfl
  have isWrite : ∀ al, (Translate.accessOf acc al).write = true := fun _ => store.write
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
      obtain ⟨⟨⟩, final, completed, post⟩ := Mem.Store.memSet2_unalignedQ_run false v
        scope store memory width aligned quantity little (by simpa only [modelAligned] using chunks) noHalves
      rw [completed]
      exact (runOK2_ok _ _).2 (execInvW_storePost hB h scope.cfg (notFetch _) (isWrite _)
        (storePage_of_quantity width quantity) post (htags _ completed))
    · have modelAligned : IsAligned__1 va n = true :=
        Mem.Store.isAligned1_of va n (by omega)
          (by unfold Mem.Store.isAligned at aligned; simpa using aligned)
      obtain ⟨⟨⟩, final, completed, post⟩ := Mem.Store.memSet2_alignedTransfer_run false false v
        scope store.gpr store.plain.2.1 memory width aligned quantity (by simp) little
        (by simpa only [modelAligned] using chunks) noHalves
      rw [completed]
      exact (runOK2_ok _ _).2 (execInvW_storePost hB h scope.cfg (notFetch _) (isWrite _)
        (storePage_of_quantity width quantity) post (htags _ completed))
  · obtain ⟨tE, hrun, hdone⟩ := memSet2_fault_entry hW ha64 h scope store memory noHalves width quantity little v
      faults
    rw [hrun]
    exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; decide,
      by rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; exact hdone⟩

/-- **The pair data-abort kind.** A GPR pair store inside one 16-byte quantity whose translation faults takes the
data abort, ending in `ReadAbortDone W sX`. -/
theorem memSet2Pair_fault_entry {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Translate.Cfg}
    (scope : Translate.InScope u va acc c) (store : Mem.Store.StoreAcc acc) (gpr : acc.acctype = .AccessType_GPR)
    (memory : Mem.Store.MemPremises u) (width : n = 8 ∨ n = 16) (quantity : Mem.Store.inQuantity16 va n)
    (little : Translate.runVal (BigEndian acc.acctype) u = some false) (v : BitVec (n * 8))
    (faults : ∀ alt ∈ (Translate.translate c (Translate.memOf u)
      (Translate.accessOf acc (Mem.Store.isAligned va (n / 2))) va).alts, ∃ kind level, alt.outcome = .fault kind level) :
    ∃ tE, Mem_set__2 va n acc true false v u = .error (.User (.Error_ExceptionTaken ())) tE ∧
      ReadAbortDone W sX tE := by
  have data : (acc.acctype == .AccessType_IFETCH) = false := by rw [gpr]; rfl
  have size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by omega
  exact Translate.Proof.memSet2_data_quantity_fault_taken_with_terminal scope store memory (by rw [gpr]; rfl) v true
    size quantity little
    (by simpa only [ite_true, Translate.Proof.pairAlign width] using
      (Translate.Proof.translateData_fault_taken_mem (n := n) scope (.inl gpr) (Mem.Store.isAligned va (n / 2))
        faults (readAbort_entry hW ha64 h (Mem.Store.isAligned va (n / 2)) scope data)))

/-- **The pair store call obligation.** At a call state `u`, a GPR pair store (`Mem_set__2 … true false`, 8 or 16
bytes) inside one 16-byte quantity, with backed, non-MMIO success alternatives, either completes keeping
`ExecInvW W sX` or takes a data abort into `ReadAbortDone W sX`. The tags of a completed store are a premise. -/
theorem memSet2Pair_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hB : DataMemoryBacked sX) (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Translate.Cfg} (scope : Translate.InScope u va acc c) (store : Mem.Store.StoreAcc acc)
    (gpr : acc.acctype = .AccessType_GPR) (memory : Mem.Store.MemPremises u) (width : n = 8 ∨ n = 16)
    (quantity : Mem.Store.inQuantity16 va n) (little : Translate.runVal (BigEndian acc.acctype) u = some false)
    (v : BitVec (n * 8))
    (ram : ∀ alt ∈ (Translate.translate c (Translate.memOf u)
      (Translate.accessOf acc (Mem.Store.isAligned va (n / 2))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (htags : ∀ t, Mem_set__2 va n acc true false v u = .ok () t → t.tags = u.tags) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_set__2 va n acc true false v u) := by
  have size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by omega
  have notFetch : ∀ al, (Translate.accessOf acc al).fetch = false := by
    intro al
    unfold Translate.accessOf
    rw [gpr]; rfl
  have isWrite : ∀ al, (Translate.accessOf acc al).write = true := fun _ => store.write
  have noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by rw [gpr]; rfl
  rcases Translate.Proof.dataTranslation_cases c (Translate.memOf u)
    (Translate.accessOf acc (Mem.Store.isAligned va (n / 2))) va (notFetch _) with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have chunks : ∀ selected ∈ (Translate.translate c (Translate.memOf u)
        (Translate.accessOf acc (Mem.Store.isAligned va (n / 2))) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 := by
      intro selected member
      rw [singleton, List.mem_singleton] at member
      subst selected
      exact ⟨pa, attrs, ng, gp, outcome,
        ram alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome⟩
    cases aligned : Mem.Store.isAligned va (n / 2)
    · obtain ⟨⟨⟩, final, completed, post⟩ := Mem.Store.memSet2_unalignedPairQ_run false v scope store memory
        width aligned quantity little (by simpa only [aligned] using chunks) noHalves
      rw [completed]
      exact (runOK2_ok _ _).2 (execInvW_storePost hB h scope.cfg (notFetch _) (isWrite _)
        (storePage_of_quantity size quantity) post (htags _ completed))
    · have natural : va.toNat % (n / 2) = 0 := by unfold Mem.Store.isAligned at aligned; simpa using aligned
      obtain ⟨⟨⟩, final, completed, post⟩ := Mem.Store.memSet2_pairQ_run false v scope store memory
        width natural quantity little (by simpa only [aligned] using chunks) noHalves
      rw [completed]
      exact (runOK2_ok _ _).2 (execInvW_pairPost hB h scope.cfg (notFetch _) (isWrite _)
        (storePage_of_quantity size quantity) post (htags _ completed))
  · obtain ⟨tE, hrun, hdone⟩ := memSet2Pair_fault_entry hW ha64 h scope store gpr memory width quantity little v
      faults
    rw [hrun]
    exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; decide,
      by rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; exact hdone⟩

/-- **write (`Mem_set`)**: the single store call obligation. -/
theorem memSet_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hB : DataMemoryBacked sX) (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Translate.Cfg} (scope : Translate.InScope u va acc c) (store : Mem.Store.StoreAcc acc)
    (memory : Mem.Store.MemPremises u)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : Mem.Store.inQuantity16 va n)
    (little : Translate.runVal (BigEndian acc.acctype) u = some false) (v : BitVec (n * 8))
    (ram : ∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (htags : ∀ t, Mem_set va n acc v u = .ok () t → t.tags = u.tags) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_set va n acc v u) := by
  unfold Mem_set at htags ⊢
  exact memSet2_runOK2 hW ha64 hB h scope store memory noHalves width quantity little _ ram htags

/-- **writeP (`Mem_set__1`), single**: `ispair = false`. -/
theorem memSet1_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hB : DataMemoryBacked sX) (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Translate.Cfg} (scope : Translate.InScope u va acc c) (store : Mem.Store.StoreAcc acc)
    (memory : Mem.Store.MemPremises u)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : Mem.Store.inQuantity16 va n)
    (little : Translate.runVal (BigEndian acc.acctype) u = some false) (v : BitVec (n * 8))
    (ram : ∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (htags : ∀ t, Mem_set__1 va n acc false v u = .ok () t → t.tags = u.tags) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_set__1 va n acc false v u) := by
  unfold Mem_set__1 at htags ⊢
  exact memSet2_runOK2 hW ha64 hB h scope store memory noHalves width quantity little _ ram htags

/-- **writeP (`Mem_set__1`), pair**: `ispair = true`, inside one 16-byte quantity. -/
theorem memSet1Pair_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hB : DataMemoryBacked sX) (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Translate.Cfg} (scope : Translate.InScope u va acc c) (store : Mem.Store.StoreAcc acc)
    (gpr : acc.acctype = .AccessType_GPR) (memory : Mem.Store.MemPremises u) (width : n = 8 ∨ n = 16)
    (quantity : Mem.Store.inQuantity16 va n) (little : Translate.runVal (BigEndian acc.acctype) u = some false)
    (v : BitVec (n * 8))
    (ram : ∀ alt ∈ (Translate.translate c (Translate.memOf u)
      (Translate.accessOf acc (Mem.Store.isAligned va (n / 2))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (htags : ∀ t, Mem_set__1 va n acc true v u = .ok () t → t.tags = u.tags) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_set__1 va n acc true v u) := by
  unfold Mem_set__1 at htags ⊢
  exact memSet2Pair_runOK2 hW ha64 hB h scope store gpr memory width quantity little _ ram htags

end


end IsaWitness.Std.Cycle.Proof
