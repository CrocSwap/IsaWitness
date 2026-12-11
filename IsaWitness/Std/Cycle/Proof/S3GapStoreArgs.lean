/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3GapReadArgs
public import IsaWitness.Std.Cycle.Proof.S3StoreCall
public import IsaWitness.Std.Cycle.Proof.S3StoreByteCrossValue
import IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
public import IsaWitness.Std.Cycle.Proof.S3GapCtx
import all IsaWitness.Std.Cycle.Proof.S3StoreByteCrossValue
import all IsaWitness.Std.Cycle.Proof.S3StoreCall
import all IsaWitness.Std.Cycle.Proof.S3GapReadArgs
import all IsaWitness.Std.Cycle.Proof.S3MemPremises
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
import IsaWitness.Std.Arch.Memory.Internal.StoreUnaligned
import IsaWitness.Std.Arch.Memory.Internal.StoreOrd

/-!
# S3 Gap 5: `.write` call-site premise from the gap context (burn-5, decisions 105/123)

At a call state `u` with `ExecInvW W sX u` under `DataMemoryBacked sX` and `MemPremises sX`, the `.write` clause of
`PartTakenQ` gives:
* `writeQ_scope`: the store's descriptor is in scope at every address.
* `memSet2_tags`: a completed single-quantity plain store keeps the tags (its `StorePost`'s last field; a faulting
  translation ends in `.error`).
* `memWritePremise_inQuantity`: disjunct 1 of `MemWritePremise` (plain store inside one 16-byte quantity).
* `memWritePremise_exclusive`: disjunct 3 (exclusive GPR store).
-/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Translate

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- The `.write` clause of `PartTakenQ` (S3TakenQ) with its state-relative `el`/`ss`/`transactional` fixed under the
invariant (decision 157): an EL0 non-secure non-transactional store. -/
@[expose] def WriteQ (n : Nat) (acc : AccessDescriptor) : Prop :=
  (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
  acc.el = EL0 ∧ acc.ss = SecurityState.SS_NonSecure ∧
  (acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) ∧
  acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
  acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false ∧
  acc.write = true ∧ acc.read = false ∧ acc.atomicop = false ∧ acc.rcw = false ∧
  (acc.exclusive = true → acc.acctype = .AccessType_GPR) ∧
  ((acc.acqsc || acc.acqpc || acc.relsc) = true → acc.acctype = .AccessType_GPR)

theorem writeQ_of {u : IsaWitness.Std.State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {v : BitVec (n * 8)} {W : Footprint} {sX : IsaWitness.Std.State} (hI : ExecInvW W sX u)
    (hQ : PartTakenQ u (.mem (.write va n acc v))) : WriteQ n acc := by
  unfold PartTakenQ at hQ
  obtain ⟨hN, hEl, hSs, hTy, hTx, rest⟩ := hQ
  obtain ⟨hEl0, hNs, hTx0⟩ := accFixed_of_execInvW hI hEl hSs hTx
  exact ⟨hN, hEl0, hNs, hTy, hTx0, rest⟩

theorem writeQ_scope {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u) {n : Nat} {acc : AccessDescriptor} (hQ : WriteQ n acc)
    (va : BitVec 64) : ∃ c : Translate.Cfg, Translate.InScope u va acc c := by
  obtain ⟨_, hEl, hSs, hTy, hTx, hNf, hFf, hLs, hTa, hA32, -⟩ := hQ
  exact inScope_of_execInvW hB hI va acc hEl hSs hTy ⟨hTx, hNf, hFf, hLs, hTa, hA32⟩

private theorem wNotNV2 {acc : AccessDescriptor}
    (hTy : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) :
    (acc.acctype == AccessType.AccessType_NV2) = false := by
  rcases hTy with h | h <;> rw [h] <;> rfl

private theorem wAccessOf_fetch {acc : AccessDescriptor} (b : Bool)
    (hTy : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) :
    (Translate.accessOf acc b).fetch = false := by
  unfold Translate.accessOf
  rcases hTy with h | h <;> rw [h] <;> rfl

/-- A completed single-quantity plain store keeps the tags: both completing branches of `memSet2_runOK2` end in a
`StorePost`, whose last field is `t.tags = u.tags`; the faulting branch returns `.error`. -/
theorem memSet2_tags {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Translate.Cfg} (scope : Translate.InScope u va acc c) (store : Mem.Store.StoreAcc acc)
    (memory : Mem.Store.MemPremises u)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : Mem.Store.inQuantity16 va n)
    (little : Translate.runVal (BigEndian acc.acctype) u = some false) (v : BitVec (n * 8))
    (ram : ∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56) :
    ∀ t, Mem_set__2 va n acc false false v u = .ok () t → t.tags = u.tags := by
  intro t ht
  have notFetch : ∀ al, (Translate.accessOf acc al).fetch = false := fun al => wAccessOf_fetch al store.gpr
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
      rw [completed] at ht
      all_goals (cases ht; obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, htg⟩ := post; exact htg)
    · have modelAligned : IsAligned__1 va n = true :=
        Mem.Store.isAligned1_of va n (by omega)
          (by unfold Mem.Store.isAligned at aligned; simpa using aligned)
      obtain ⟨⟨⟩, final, completed, post⟩ := Mem.Store.memSet2_alignedTransfer_run false false v
        scope store.gpr store.plain.2.1 memory width aligned quantity (by simp) little
        (by simpa only [modelAligned] using chunks) noHalves
      rw [completed] at ht
      all_goals (cases ht; obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, htg⟩ := post; exact htg)
  · obtain ⟨tE, hrun, -⟩ := memSet2_fault_entry hW ha64 h scope store memory noHalves width quantity little v
      faults
    rw [hrun] at ht
    all_goals cases ht

/-- `memSet2_tags` at the `.write` call (`Mem_set` is `Mem_set__2 … false false`). -/
theorem memSet_tags {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Translate.Cfg} (scope : Translate.InScope u va acc c) (store : Mem.Store.StoreAcc acc)
    (memory : Mem.Store.MemPremises u)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : Mem.Store.inQuantity16 va n)
    (little : Translate.runVal (BigEndian acc.acctype) u = some false) (v : BitVec (n * 8))
    (ram : ∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56) :
    ∀ t, Mem_set va n acc v u = .ok () t → t.tags = u.tags := by
  unfold Mem_set
  exact memSet2_tags hW ha64 h scope store memory noHalves width quantity little _ ram

/-- **Gap 5, disjunct 1**: a plain store inside one 16-byte quantity (not the ASIMD 16-byte halves split). -/
theorem memWritePremise_inQuantity {W : Footprint} (hW : WriteFpOK W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} (v : BitVec (n * 8)) (hQ : WriteQ n acc)
    (hEx : acc.exclusive = false) (hOrd : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (hIn : inQuantity16 va n)
    (hNoHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) :
    MemWritePremise u va n acc v := by
  obtain ⟨c, hSc⟩ := writeQ_scope hB hI hQ va
  obtain ⟨hWd, -, -, hTy, -, -, -, -, -, -, hWr, hRd, hAt, hRcw, -⟩ := hQ
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hOrd
  obtain ⟨⟨hAq, hAp⟩, hRl⟩ := hOrd
  have hSt : Mem.Store.StoreAcc acc :=
    ⟨hTy, hWr, hRd, ⟨hEx, hAt, hAq, hAp, hRl, hRcw⟩⟩
  have hMu := memPremises_of_execInvW hB hI hM
  have hL := bigEndian_false_of_execInvW hB hI _ (wNotNV2 hTy)
  have hRam : ∀ alt ∈ (Translate.translate c (Translate.memOf u)
      (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 := by
    intro alt halt pa attrs ng gp hok
    obtain ⟨h1, h2, -⟩ := quantityBacked_of_execInvW hB hI hSc.cfg (wAccessOf_fetch _ hTy) hWd hIn alt halt
      pa attrs ng gp hok
    exact ⟨h1, h2⟩
  unfold MemWritePremise
  exact Or.inl ⟨c, hSc, hSt, hMu, hNoHalves, hWd, hIn, hL, hRam,
    memSet_tags hW ha64 hI hSc hSt hMu hNoHalves hWd hIn hL v hRam⟩

/-- **Gap 5, disjunct 3**: an exclusive store (GPR by the `.write` clause). -/
theorem memWritePremise_exclusive {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} (v : BitVec (n * 8)) (hQ : WriteQ n acc)
    (hEx : acc.exclusive = true) :
    MemWritePremise u va n acc v := by
  obtain ⟨c, hSc⟩ := writeQ_scope hB hI hQ va
  obtain ⟨hWd, -, -, hTy, -, -, -, -, -, -, hWr, -, -, hRcw, hExG, -⟩ := hQ
  have hG := hExG hEx
  unfold MemWritePremise
  refine Or.inr (Or.inr (Or.inl ⟨c, hSc, hG, hEx, hRcw, hWr, memPremises_of_execInvW hB hI hM,
    bigEndian_false_of_execInvW hB hI _ (wNotNV2 (Or.inl hG)), hWd, fun hIn alt halt pa a g p hok => ?_⟩))
  obtain ⟨h1, h2, -⟩ := quantityBacked_of_execInvW hB hI hSc.cfg (wAccessOf_fetch _ (Or.inl hG)) hWd hIn alt halt
    pa a g p hok
  exact ⟨h1, h2⟩


/-- A memory reached from `u.mem` by the crossing store's own lane steps (`StoreWalked`) keeps `TakenInv sX`: each step
is a walk's flag update (`takenInv_update_at`) and then one byte stored at its ok output (`takenInv_store`, the
alternative mapped back to `sX` by `takenInv_translate`). -/
theorem takenInv_storeWalked {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u)
    {c : Translate.Cfg} {acc : AccessDescriptor} {va : BitVec 64} {n : Nat}
    (hTy : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) (hWr : acc.write = true)
    (hcfgs : ∀ j < n, Translate.cfgAt sX (va + BitVec.ofNat 64 j) = some c)
    {m : Std.ExtHashMap Nat (BitVec 8)} (hw : Translate.Proof.StoreWalked c acc va n u.mem m) :
    TakenInv sX { u with mem := m } := by
  unfold Translate.Proof.StoreWalked at hw
  apply hw (fun m => TakenInv sX { u with mem := m })
  · exact takenInv_of_execInvW hI
  · intro x y hx hstep
    unfold Translate.Proof.StoreStep at hstep
    obtain ⟨al, j, hj, alt, hmem, pa, attrs, ng, gp, hok, byte, rfl⟩ := hstep
    have he1 : TakenInv sX { u with mem := Translate.applyUpdate c.ee x alt.update } := by
      cases hu : alt.update with
      | none => simpa [Translate.applyUpdate, hu] using hx
      | some up =>
        exact takenInv_update_at hx (hcfgs j hj)
          (e' := { u with mem := Translate.applyUpdate c.ee x (some up) }) hmem hu rfl rfl
    obtain ⟨alt0, h0, ho0⟩ := (takenInv_translate hx (hcfgs j hj) _).2 alt hmem pa attrs ng gp hok
    exact takenInv_store hB he1 (hcfgs j hj) (wAccessOf_fetch al hTy) hWr h0 ho0 byte
      (fun i hi => by
        have hi0 : i = 0 := by omega
        subst hi0
        rfl) rfl rfl

/-- The per-byte backing of a crossing store, with the store-vs-walk no-alias clause of `MemWritePremise`
disjuncts 2 and 4: each lane's ok output (on a memory the store's own lane steps reached) is RAM below `2^56`
(`takenInv_pageBacked`), and is not inside any descriptor a lane's walk reads at `u` (`tablesProtected`, at `sX`,
where `takenInv_translate` places both the output and the reads). -/
theorem storeCrossBacking {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Translate.Cfg} (hTy : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (hWr : acc.write = true)
    (hcfgsX : ∀ j < n, Translate.cfgAt sX (va + BitVec.ofNat 64 j) = some c)
    (hcfgsU : ∀ j < n, Translate.cfgAt u (va + BitVec.ofNat 64 j) = some c) :
    ∀ i < n, ∀ aligned (t : IsaWitness.Std.State), t.regs = u.regs →
      Translate.Proof.CrossingReadMemory u c acc va n t.mem →
      Translate.Proof.StoreWalked c acc va n u.mem t.mem →
      ∀ alt ∈ (Translate.translate c (Translate.memOf t) (Translate.accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          Translate.isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56 ∧
          ∀ j < n, ∀ a ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc true)
            (va + BitVec.ofNat 64 j)).reads, ∀ k < 8, pa ≠ a + k := by
  intro i hi aligned t _ _ hwalk alt halt pa attrs ng gp hok
  have hTI := takenInv_storeWalked hB hI hTy hWr hcfgsX hwalk
  have hcfgT : Translate.cfgAt { u with mem := t.mem } (va + BitVec.ofNat 64 i) = some c :=
    Translate.Proof.cfgAt_some_of_regs (hcfgsU i hi) rfl
  obtain ⟨hmm, hlt, -⟩ := takenInv_pageBacked hB hTI hcfgT (hcfgT.trans (hcfgsX i hi).symm)
    (wAccessOf_fetch aligned hTy) halt hok (n := 1) (by omega)
  refine ⟨by simpa using hmm 0 (by omega), hlt, ?_⟩
  intro j hj a ha k hk heq
  obtain ⟨alt0, h0, ho0⟩ := (takenInv_translate hTI (hcfgsX i hi) _).2 alt halt pa attrs ng gp hok
  have hreads := (takenInv_translate (takenInv_of_execInvW hI) (hcfgsX j hj) (Translate.accessOf acc true)).1
  have ha' : a ∈ (Translate.translate c (Translate.memOf sX) (Translate.accessOf acc true)
      (va + BitVec.ofNat 64 j)).reads := by
    rw [← hreads]; exact ha
  obtain ⟨h7, h0'⟩ := hB.tablesProtected _ c (hcfgsX i hi) _ (wAccessOf_fetch aligned hTy) hWr alt0 h0
    pa attrs ng gp ho0 _ c (hcfgsX j hj) _ a ha'
  unfold pageBase at h7 h0'
  omega


/-- Every byte of a non-straddling store is in scope under the configuration of `va`. -/
theorem writeQ_scopes {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u) {n : Nat} {acc : AccessDescriptor} (hQ : WriteQ n acc)
    {va : BitVec 64} {c : Translate.Cfg} (hcfgs : ∀ j < n, Translate.cfgAt u (va + BitVec.ofNat 64 j) = some c) :
    ∀ i < n, Translate.InScope u (va + BitVec.ofNat 64 i) acc c := by
  intro i hi
  obtain ⟨c', hSc'⟩ := writeQ_scope hB hI hQ (va + BitVec.ofNat 64 i)
  have := Option.some.inj (hSc'.cfg.symm.trans (hcfgs i hi))
  subst this
  exact hSc'

/-- **Gap 5, disjunct 2**: an ordered (release) store, outside the ASIMD 16-byte halves split; crossing stores
under `NoVaRangeStraddle`. -/
theorem memWritePremise_ordered {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} (v : BitVec (n * 8)) (hQ : WriteQ n acc)
    (hEx : acc.exclusive = false) (hOrd : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (hNS : NoVaRangeStraddle va n)
    (hNoHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) :
    MemWritePremise u va n acc v := by
  obtain ⟨c, hSc⟩ := writeQ_scope hB hI hQ va
  obtain ⟨hcfgsU, hcfgsX⟩ := straddle_cfgs hI hSc.cfg hNS
  have hScs := writeQ_scopes hB hI hQ hcfgsU
  obtain ⟨hWd, -, -, hTy, -, -, -, -, -, -, hWr, -, hAt, hRcw, -⟩ := hQ
  unfold MemWritePremise
  refine Or.inr (Or.inl ⟨c, hSc, hTy, hNoHalves, hEx, hAt, hRcw, hWr, memPremises_of_execInvW hB hI hM, hWd, hOrd,
    bigEndian_false_of_execInvW hB hI _ (wNotNV2 hTy), fun _ => hScs, fun hIn alt halt pa a g p hok => ?_,
    fun _ => storeCrossBacking hB hI hTy hWr hcfgsX hcfgsU⟩)
  obtain ⟨h1, h2, -⟩ := quantityBacked_of_execInvW hB hI hSc.cfg (wAccessOf_fetch _ hTy) hWd hIn alt halt
    pa a g p hok
  exact ⟨h1, h2⟩


/-- **Gap 5, disjunct 4 body** (decision 123, `MemWritePremise` disjunct 4 as in surge-stageb's 6829904): a plain
store crossing a 16-byte quantity under `NoVaRangeStraddle`. Stated as the disjunct's body, so it builds before the
fifth-disjunct `MemWritePremise` reaches this tree; `Or.inr` places it. -/
theorem writeCross_body {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} (hQ : WriteQ n acc)
    (hEx : acc.exclusive = false) (hOrd : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (hCross : ¬ inQuantity16 va n) (hNS : NoVaRangeStraddle va n)
    (hNoHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) :
    ∃ c : Translate.Cfg,
      Translate.InScope u va acc c ∧ (∀ i < n, Translate.InScope u (va + BitVec.ofNat 64 i) acc c) ∧
      Mem.Store.StoreAcc acc ∧ Mem.Store.MemPremises u ∧
      (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
      (n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ IsAligned__1 va (n : Int) = false ∧ ¬ Mem.Store.inQuantity16 va n ∧
      Translate.runVal (BigEndian acc.acctype) u = some false ∧
      (∀ i < n, ∀ aligned (t : IsaWitness.Std.State), t.regs = u.regs →
        Translate.Proof.CrossingReadMemory u c acc va n t.mem → Translate.Proof.StoreWalked c acc va n u.mem t.mem →
        ∀ alt ∈ (Translate.translate c (Translate.memOf t) (Translate.accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            Translate.isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56 ∧
            ∀ j < n, ∀ a ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc true)
              (va + BitVec.ofNat 64 j)).reads, ∀ k < 8, pa ≠ a + k) := by
  obtain ⟨c, hSc⟩ := writeQ_scope hB hI hQ va
  obtain ⟨hcfgsU, hcfgsX⟩ := straddle_cfgs hI hSc.cfg hNS
  have hScs := writeQ_scopes hB hI hQ hcfgsU
  obtain ⟨hWd, -, -, hTy, -, -, -, -, -, -, hWr, hRd, hAt, hRcw, -⟩ := hQ
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hOrd
  obtain ⟨⟨hAq, hAp⟩, hRl⟩ := hOrd
  exact ⟨c, hSc, hScs, ⟨hTy, hWr, hRd, ⟨hEx, hAt, hAq, hAp, hRl, hRcw⟩⟩, memPremises_of_execInvW hB hI hM, hNoHalves,
    width_of_cross hWd hCross, misaligned_of_cross hWd hCross, hCross,
    bigEndian_false_of_execInvW hB hI _ (wNotNV2 hTy), storeCrossBacking hB hI hTy hWr hcfgsX hcfgsU⟩


/-- **Gap 5, disjunct 5 body** (decision 132, `MemWritePremise` disjunct 5 as in surge-stageb's 253f6da): a plain
16-byte ASIMD store on an 8-byte boundary (the model's two-halves split, `memSet2SimdHalves_runOK2` at pair = false).
The second half's state keeps `ExecInvW` by `execInvW_pairPost` (tags from `PairPost`'s last field). -/
theorem writeHalves_body {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {acc : AccessDescriptor} (hQ : WriteQ 16 acc)
    (hEx : acc.exclusive = false) (hOrd : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (hAs : acc.acctype = .AccessType_ASIMD) (hAl8 : IsAligned__1 va 8 = true) (hNS : NoVaRangeStraddle va 16) :
    ∃ c : Translate.Cfg,
      Translate.InScope u va acc c ∧ Mem.Store.StoreAcc acc ∧ Mem.Store.MemPremises u ∧
      va.toNat % 8 = 0 ∧ acc.acctype = .AccessType_ASIMD ∧
      Translate.runVal (BigEndian acc.acctype) u = some false ∧
      (∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va 16)) va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ i < 8, Translate.isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56) ∧
      (∀ low t, Mem.Store.PairPost u (Translate.translate c (Translate.memOf u)
          (Translate.accessOf acc (IsAligned__1 va 16)) va) c.ee 8 low t →
        Translate.InScope t (BitVec.addInt va 8) acc c ∧
        ∀ alt ∈ (Translate.translate c (Translate.memOf t) (Translate.accessOf acc (IsAligned__1 va 16))
            (BitVec.addInt va 8)).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < 8, Translate.isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56) := by
  obtain ⟨c, hSc⟩ := writeQ_scope hB hI hQ va
  obtain ⟨-, hEl, hSs, hTy, hTx, hNf, hFf, hLs, hTa, hA32, hWr, hRd, hAt, hRcw, -⟩ := hQ
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hOrd
  obtain ⟨⟨hAq, hAp⟩, hRl⟩ := hOrd
  have h8 : va.toNat % 8 = 0 := by
    have h := (readAlignment_eq va (n := 8) (by simp)).symm.trans hAl8
    unfold isAligned at h
    simpa using h
  have hcfg8 : Translate.cfgAt u (BitVec.addInt va 8) = some c := by
    rw [show BitVec.addInt va 8 = va + BitVec.ofNat 64 8 from addInt_natCast va 8]
    exact (straddle_cfgs hI hSc.cfg hNS).1 8 (by omega)
  refine ⟨c, hSc, ⟨hTy, hWr, hRd, ⟨hEx, hAt, hAq, hAp, hRl, hRcw⟩⟩, memPremises_of_execInvW hB hI hM, h8, hAs,
    bigEndian_false_of_execInvW hB hI _ (wNotNV2 hTy), ?_, ?_⟩
  · intro alt halt pa a g p hok
    obtain ⟨hmm, hlt, -⟩ := quantityBacked_of_execInvW hB hI hSc.cfg (wAccessOf_fetch _ hTy)
      (n := 8) (by simp) (half_inQuantity h8) alt halt pa a g p hok
    exact ⟨hmm, hlt⟩
  · intro low t hpost
    have htags : t.tags = u.tags := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ht⟩ := hpost; exact ht
    have hregs : t.regs = u.regs := by obtain ⟨_, _, _, _, _, _, _, hr, _⟩ := hpost; exact hr
    have hIt := execInvW_pairPost hB hI hSc.cfg (wAccessOf_fetch _ hTy) hWr
      (storePage_of_quantity (n := 8) (by simp) (half_inQuantity h8)) hpost htags
    have hcfgT : Translate.cfgAt t (BitVec.addInt va 8) = some c :=
      Translate.Proof.cfgAt_some_of_regs hcfg8 hregs
    obtain ⟨c', hSc'⟩ := inScope_of_execInvW hB hIt (BitVec.addInt va 8) acc hEl hSs hTy
      ⟨hTx, hNf, hFf, hLs, hTa, hA32⟩
    have := Option.some.inj (hSc'.cfg.symm.trans hcfgT)
    subst this
    refine ⟨hSc', fun alt halt pa a g p hok => ?_⟩
    have h8' : (BitVec.addInt va 8).toNat % 8 = 0 := by
      rw [show BitVec.addInt va 8 = va + BitVec.ofNat 64 8 from addInt_natCast va 8, BitVec.toNat_add]
      simp only [BitVec.toNat_ofNat]; omega
    obtain ⟨hmm, hlt, -⟩ := quantityBacked_of_execInvW hB hIt hcfgT (wAccessOf_fetch _ hTy)
      (n := 8) (by simp) (half_inQuantity h8') alt halt pa a g p hok
    exact ⟨hmm, hlt⟩

/-- **Gap 5, `.write`**: every `MemWritePremise` disjunct from the `.write` clause, by cases (exclusive / ASIMD
halves / ordered / in one quantity). `hNS` is decision 111's explicit per-access premise. `hOrdG` (an ordered store
is GPR) is true of every inventory emitter (decision 132 census) but is not in the `.write` clause; it closes the
ordered ASIMD-halves case, which no disjunct covers. -/
theorem memWritePremise_of_writeQ {W : Footprint} (hW : WriteFpOK W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} (v : BitVec (n * 8)) (hQ : WriteQ n acc)
    (hNS : NoVaRangeStraddle va n) :
    MemWritePremise u va n acc v := by
  have hOrdG : (acc.acqsc || acc.acqpc || acc.relsc) = true → acc.acctype = .AccessType_GPR := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := hQ; exact h
  cases hEx : acc.exclusive
  · cases hH : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8)
    · cases hOrd : (acc.acqsc || acc.acqpc || acc.relsc)
      · by_cases hIn : inQuantity16 va n
        · exact memWritePremise_inQuantity hW ha64 hB hM hI v hQ hEx hOrd hIn hH
        · unfold MemWritePremise
          exact Or.inr (Or.inr (Or.inr (Or.inl (writeCross_body hB hM hI hQ hEx hOrd hIn hNS hH))))
      · exact memWritePremise_ordered hB hM hI v hQ hEx hOrd hNS hH
    · simp only [Bool.and_eq_true, beq_iff_eq] at hH
      obtain ⟨⟨hAsB, rfl⟩, hAl8⟩ := hH
      have hAs : acc.acctype = .AccessType_ASIMD := by
        revert hAsB; cases acc.acctype <;> intro h <;> first | rfl | exact absurd h (by decide)
      cases hOrd : (acc.acqsc || acc.acqpc || acc.relsc)
      · unfold MemWritePremise
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, writeHalves_body hB hM hI hQ hEx hOrd hAs hAl8 hNS⟩)))
      · exact absurd ((hOrdG hOrd).symm.trans hAs) (fun h => by cases h)
  · exact memWritePremise_exclusive hB hM hI v hQ hEx

/-- **Gap 5 closer (`.write`)**: `memStoreArgs.1` from the gap context, `MemPremises sX` from `S3HypBase.memCfg`
along the prefix (as for Gaps 4 and 6). `hW` / `ha64` are in scope at the dispatcher (`memWrite_runOK2_of_premise`). -/
theorem memWriteArgs_of_gapCtx {W : Footprint} (hW : WriteFpOK W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hC : GapCtx W sX) (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u)
    (hNS : ∀ va n acc v, PartTakenQ u (.mem (.write va n acc v)) → NoVaRangeStraddle va n) :
    ∀ va n acc v, PartTakenQ u (.mem (.write va n acc v)) → MemWritePremise u va n acc v := by
  intro va n acc v hQ
  obtain ⟨_, _, _, _, _, _, _, H, hReach⟩ := hC.reach
  exact memWritePremise_of_writeQ hW ha64 hB (memPremises_reachExec H hReach H.memCfg) hI v (writeQ_of hI hQ)
    (hNS va n acc v hQ)


/-! ## `.writeP` (`Mem_set__1`): the GPR pair store -/

/-- A completed single-quantity pair store keeps the tags (both completing branches of `memSet2Pair_runOK2` end in
`StorePost` / `PairPost`, whose last field is `t.tags = u.tags`; the faulting branch returns `.error`). -/
theorem memSet2Pair_tags {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Translate.Cfg} (scope : Translate.InScope u va acc c) (store : Mem.Store.StoreAcc acc)
    (gpr : acc.acctype = .AccessType_GPR) (memory : Mem.Store.MemPremises u) (width : n = 8 ∨ n = 16)
    (quantity : Mem.Store.inQuantity16 va n) (little : Translate.runVal (BigEndian acc.acctype) u = some false)
    (v : BitVec (n * 8))
    (ram : ∀ alt ∈ (Translate.translate c (Translate.memOf u)
      (Translate.accessOf acc (Mem.Store.isAligned va (n / 2))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56) :
    ∀ t, Mem_set__2 va n acc true false v u = .ok () t → t.tags = u.tags := by
  intro t ht
  have notFetch : ∀ al, (Translate.accessOf acc al).fetch = false := fun al => wAccessOf_fetch al (Or.inl gpr)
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
      rw [completed] at ht
      all_goals (cases ht; obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, htg⟩ := post; exact htg)
    · have natural : va.toNat % (n / 2) = 0 := by unfold Mem.Store.isAligned at aligned; simpa using aligned
      obtain ⟨⟨⟩, final, completed, post⟩ := Mem.Store.memSet2_pairQ_run false v scope store memory
        width natural quantity little (by simpa only [aligned] using chunks) noHalves
      rw [completed] at ht
      all_goals (cases ht; obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, htg⟩ := post; exact htg)
  · obtain ⟨tE, hrun, -⟩ := memSet2Pair_fault_entry hW ha64 h scope store gpr memory width quantity little v
      faults
    rw [hrun] at ht
    all_goals cases ht

/-- `memSet2Pair_tags` at the `.writeP` call (`Mem_set__1 … true` is `Mem_set__2 … true false`). -/
theorem memSet1Pair_tags {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Translate.Cfg} (scope : Translate.InScope u va acc c) (store : Mem.Store.StoreAcc acc)
    (gpr : acc.acctype = .AccessType_GPR) (memory : Mem.Store.MemPremises u) (width : n = 8 ∨ n = 16)
    (quantity : Mem.Store.inQuantity16 va n) (little : Translate.runVal (BigEndian acc.acctype) u = some false)
    (v : BitVec (n * 8))
    (ram : ∀ alt ∈ (Translate.translate c (Translate.memOf u)
      (Translate.accessOf acc (Mem.Store.isAligned va (n / 2))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56) :
    ∀ t, Mem_set__1 va n acc true v u = .ok () t → t.tags = u.tags := by
  unfold Mem_set__1
  exact memSet2Pair_tags hW ha64 h scope store gpr memory width quantity little _ ram

/-- The `.writeP` clause of `PartTakenQ` (S3TakenQ) with `el`/`ss`/`transactional` fixed under the invariant
(decision 157). -/
@[expose] def WritePQ (n : Nat) (acc : AccessDescriptor) (pair : Bool) : Prop :=
  (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
  acc.el = EL0 ∧ acc.ss = SecurityState.SS_NonSecure ∧
  (acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) ∧
  acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
  acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false ∧
  acc.write = true ∧ acc.read = false ∧ acc.atomicop = false ∧ acc.rcw = false ∧
  (acc.exclusive = true → acc.acctype = .AccessType_GPR) ∧
  (pair = true → n = 8 ∨ n = 16) ∧
  (pair = true → acc.acctype = .AccessType_GPR ∧ acc.exclusive = false) ∧
  (acc.exclusive = false → acc.acqsc = false ∧ acc.acqpc = false ∧ acc.relsc = false) ∧
  (acc.exclusive = true → pair = false) ∧
  pair = true

theorem writePQ_of {u : IsaWitness.Std.State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {pair : Bool}
    {v : BitVec (n * 8)} {W : Footprint} {sX : IsaWitness.Std.State} (hI : ExecInvW W sX u)
    (hQ : PartTakenQ u (.mem (.writeP va n acc pair v))) : WritePQ n acc pair := by
  unfold PartTakenQ at hQ
  obtain ⟨hN, hEl, hSs, hTy, hTx, rest⟩ := hQ
  obtain ⟨hEl0, hNs, hTx0⟩ := accFixed_of_execInvW hI hEl hSs hTx
  exact ⟨hN, hEl0, hNs, hTy, hTx0, rest⟩

theorem writePQ_scope {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u) {n : Nat} {acc : AccessDescriptor} {pair : Bool}
    (hQ : WritePQ n acc pair) (va : BitVec 64) : ∃ c : Translate.Cfg, Translate.InScope u va acc c := by
  obtain ⟨_, hEl, hSs, hTy, hTx, hNf, hFf, hLs, hTa, hA32, -⟩ := hQ
  exact inScope_of_execInvW hB hI va acc hEl hSs hTy ⟨hTx, hNf, hFf, hLs, hTa, hA32⟩

/-- The pair store's descriptor facts: GPR, a plain data store, width 8 or 16. -/
theorem writePQ_pair {n : Nat} {acc : AccessDescriptor} (hQ : WritePQ n acc true) :
    acc.acctype = .AccessType_GPR ∧ Mem.Store.StoreAcc acc ∧ (n = 8 ∨ n = 16) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hWr, hRd, hAt, hRcw, -, hW8, hGE, hOrd, -⟩ := hQ
  obtain ⟨hG, hEx⟩ := hGE rfl
  obtain ⟨hAq, hAp, hRl⟩ := hOrd hEx
  exact ⟨hG, ⟨Or.inl hG, hWr, hRd, ⟨hEx, hAt, hAq, hAp, hRl, hRcw⟩⟩, hW8 rfl⟩

/-- **Gap 5 `.writeP`, disjunct 2**: a GPR pair store inside one 16-byte quantity. -/
theorem memWritePPremise_pairInQuantity {W : Footprint} (hW : WriteFpOK W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} (v : BitVec (n * 8)) (hQ : WritePQ n acc true)
    (hIn : inQuantity16 va n) :
    MemWritePPremise u va n acc true v := by
  obtain ⟨c, hSc⟩ := writePQ_scope hB hI hQ va
  obtain ⟨hG, hSt, hW8⟩ := writePQ_pair hQ
  have hMu := memPremises_of_execInvW hB hI hM
  have hL := bigEndian_false_of_execInvW hB hI _ (wNotNV2 (Or.inl hG))
  have hWd : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by omega
  have hRam : ∀ alt ∈ (Translate.translate c (Translate.memOf u)
      (Translate.accessOf acc (Mem.Store.isAligned va (n / 2))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 := by
    intro alt halt pa attrs ng gp hok
    obtain ⟨h1, h2, -⟩ := quantityBacked_of_execInvW hB hI hSc.cfg (wAccessOf_fetch _ (Or.inl hG)) hWd hIn alt halt
      pa attrs ng gp hok
    exact ⟨h1, h2⟩
  unfold MemWritePPremise
  exact Or.inr (Or.inl ⟨rfl, c, hSc, hSt, hG, hMu, hW8, hIn, hL, hRam,
    memSet1Pair_tags hW ha64 hI hSc hSt hG hMu hW8 hIn hL v hRam⟩)

/-- **Gap 5 `.writeP`, pair crossing body** (`MemWritePOPremise` disjunct 3's body at pair = true): a GPR pair store
aligned to its half and crossing a 16-byte quantity, under `NoVaRangeStraddle`. The second half's state keeps
`ExecInvW` by `execInvW_storePost`. -/
theorem writePairCross_body {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} (hQ : WritePQ n acc true)
    (hAl : Mem.Store.isAligned va (n / 2) = true) (hCross : ¬ Mem.Store.inQuantity16 va n)
    (hNS : NoVaRangeStraddle va n) :
    ∃ c : Translate.Cfg,
      Translate.InScope u va acc c ∧ Mem.Store.StoreAcc acc ∧ acc.acctype = .AccessType_GPR ∧
      Mem.Store.MemPremises u ∧ (n = 8 ∨ n = 16) ∧ Mem.Store.isAligned va (n / 2) = true ∧
      ¬ Mem.Store.inQuantity16 va n ∧ Translate.runVal (BigEndian acc.acctype) u = some false ∧
      (∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc true) va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ i < Mem.Store.readHalf n, Translate.isMMIO (pa + i) = false) ∧ pa + Mem.Store.readHalf n ≤ 2 ^ 56) ∧
      (∀ low t,
        Mem.Store.StorePost u (Translate.translate c (Translate.memOf u) (Translate.accessOf acc true) va) c.ee
          (Mem.Store.readHalf n) low t →
        Translate.InScope t (BitVec.addInt va (Mem.Store.readHalf n)) acc c ∧
          ∀ alt ∈ (Translate.translate c (Translate.memOf t) (Translate.accessOf acc true)
            (BitVec.addInt va (Mem.Store.readHalf n))).alts, ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
              (∀ i < Mem.Store.readHalf n, Translate.isMMIO (pa + i) = false) ∧
                pa + Mem.Store.readHalf n ≤ 2 ^ 56) := by
  obtain ⟨c, hSc⟩ := writePQ_scope hB hI hQ va
  obtain ⟨hG, hSt, hW⟩ := writePQ_pair hQ
  have hQ' := hQ
  obtain ⟨-, hEl, hSs, hTy, hTx, hNf, hFf, hLs, hTa, hA32, -⟩ := hQ'
  have hh := readHalf_of hW
  have hHW : readHalf n = 1 ∨ readHalf n = 2 ∨ readHalf n = 4 ∨ readHalf n = 8 ∨ readHalf n = 16 := by
    rw [hh]; omega
  have hHal : isAligned va (readHalf n) = true := by rw [hh]; exact hAl
  have hq1 := inQuantity16_of_aligned hHW hHal
  have hmod : va.toNat % readHalf n = 0 := by unfold isAligned at hHal; simpa using hHal
  have hcfgH : Translate.cfgAt u (BitVec.addInt va (readHalf n)) = some c := by
    rw [addInt_natCast]
    exact (straddle_cfgs hI hSc.cfg hNS).1 _ (by rw [hh]; omega)
  refine ⟨c, hSc, hSt, hG, memPremises_of_execInvW hB hI hM, hW, hAl, hCross,
    bigEndian_false_of_execInvW hB hI _ (wNotNV2 (Or.inl hG)), ?_, ?_⟩
  · intro alt halt pa a g p hok
    obtain ⟨hmm, hlt, -⟩ := quantityBacked_of_execInvW hB hI hSc.cfg (wAccessOf_fetch _ (Or.inl hG))
      hHW hq1 alt halt pa a g p hok
    exact ⟨hmm, hlt⟩
  · intro low t hpost
    have htags : t.tags = u.tags := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, ht⟩ := hpost; exact ht
    have hregs : t.regs = u.regs := by obtain ⟨_, _, _, _, _, _, _, hr, _⟩ := hpost; exact hr
    have hIt := execInvW_storePost hB hI hSc.cfg (wAccessOf_fetch _ (Or.inl hG)) hSt.write
      (storePage_of_quantity hHW hq1) hpost htags
    have hcfgT : Translate.cfgAt t (BitVec.addInt va (readHalf n)) = some c :=
      Translate.Proof.cfgAt_some_of_regs hcfgH hregs
    obtain ⟨c', hSc'⟩ := inScope_of_execInvW hB hIt (BitVec.addInt va (readHalf n)) acc hEl hSs hTy
      ⟨hTx, hNf, hFf, hLs, hTa, hA32⟩
    have := Option.some.inj (hSc'.cfg.symm.trans hcfgT)
    subst this
    refine ⟨hSc', fun alt halt pa a g p hok => ?_⟩
    have hq2 : inQuantity16 (BitVec.addInt va (readHalf n)) (readHalf n) := by
      apply inQuantity16_of_aligned hHW
      unfold isAligned
      rw [addInt_natCast, BitVec.toNat_add]
      simp only [BitVec.toNat_ofNat, beq_iff_eq]
      rw [hh] at hmod ⊢
      rcases hW with rfl | rfl <;> omega
    obtain ⟨hmm, hlt, -⟩ := quantityBacked_of_execInvW hB hIt hcfgT (wAccessOf_fetch _ (Or.inl hG))
      hHW hq2 alt halt pa a g p hok
    exact ⟨hmm, hlt⟩

/-- **Gap 5 `.writePO`** (decision 138 (a)): `PartTakenQ` rules the call out. -/
theorem writePO_absurd {u : IsaWitness.Std.State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {pair : Bool}
    {hi : Bool} {v : BitVec (n * 8)} (hQ : PartTakenQ u (.mem (.writePO va n acc pair hi v))) : False := by
  unfold PartTakenQ at hQ
  exact hQ

/-- Every byte of a non-straddling pair store is in scope under the configuration of `va`. -/
theorem writePQ_scopes {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u) {n : Nat} {acc : AccessDescriptor} {pair : Bool}
    (hQ : WritePQ n acc pair)
    {va : BitVec 64} {c : Translate.Cfg} (hcfgs : ∀ j < n, Translate.cfgAt u (va + BitVec.ofNat 64 j) = some c) :
    ∀ i < n, Translate.InScope u (va + BitVec.ofNat 64 i) acc c := by
  intro i hi
  obtain ⟨c', hSc'⟩ := writePQ_scope hB hI hQ (va + BitVec.ofNat 64 i)
  have := Option.some.inj (hSc'.cfg.symm.trans (hcfgs i hi))
  subst this
  exact hSc'

/-- **Gap 5 `.writeP`, byte-crossing body** (decision 138 (c); `MemWritePOPremise` disjunct 4's body at
pair = true): a GPR pair store not aligned to its half, crossing a 16-byte quantity, under `NoVaRangeStraddle`.
The proof is `writeCross_body`'s. -/
theorem writePByteCross_body {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} (hQ : WritePQ n acc true)
    (hAl : Mem.Store.isAligned va (n / 2) = false) (hCross : ¬ Mem.Store.inQuantity16 va n)
    (hNS : NoVaRangeStraddle va n) :
    ∃ c : Translate.Cfg,
      Translate.InScope u va acc c ∧
      (∀ i < n, Translate.InScope u (va + BitVec.ofNat 64 i) acc c) ∧
      Mem.Store.StoreAcc acc ∧ Mem.Store.MemPremises u ∧
      (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
      (n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
      IsAligned__1 va (if true then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false ∧
      ¬ Mem.Store.inQuantity16 va n ∧ Translate.runVal (BigEndian acc.acctype) u = some false ∧
      (∀ i < n, ∀ aligned (t : IsaWitness.Std.State), t.regs = u.regs →
        Translate.Proof.CrossingReadMemory u c acc va n t.mem →
        Translate.Proof.StoreWalked c acc va n u.mem t.mem →
        ∀ alt ∈ (Translate.translate c (Translate.memOf t) (Translate.accessOf acc aligned)
          (va + BitVec.ofNat 64 i)).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            Translate.isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56 ∧
            ∀ j < n, ∀ a ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc true)
              (va + BitVec.ofNat 64 j)).reads, ∀ k < 8, pa ≠ a + k) := by
  obtain ⟨c, hSc⟩ := writePQ_scope hB hI hQ va
  obtain ⟨hcfgsU, hcfgsX⟩ := straddle_cfgs hI hSc.cfg hNS
  have hScs := writePQ_scopes hB hI hQ hcfgsU
  obtain ⟨hG, hSt, hW8⟩ := writePQ_pair hQ
  have hNoHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
    rw [hG]; rfl
  have hMis : IsAligned__1 va (if true then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false := by
    rcases hW8 with rfl | rfl
    · exact isAligned1_false va 4 (by decide) hAl
    · exact isAligned1_false va 8 (by decide) hAl
  exact ⟨c, hSc, hScs, hSt, memPremises_of_execInvW hB hI hM, hNoHalves, by omega, hMis, hCross,
    bigEndian_false_of_execInvW hB hI _ (wNotNV2 (Or.inl hG)),
    storeCrossBacking hB hI (Or.inl hG) hSt.write hcfgsX hcfgsU⟩

/-- **Gap 5 `.writeP` producer** (decision 138): `PartTakenQ`'s `.writeP` clause forces `pair = true`; in one 16-byte
quantity is disjunct 2, crossing aligned to the half is disjunct 4 (pair-cross), crossing misaligned is disjunct 5
(byte-cross). -/
theorem memWritePPremise_of_writePQ {W : Footprint} (hW : WriteFpOK W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {pair : Bool} (v : BitVec (n * 8))
    (hQ : WritePQ n acc pair) (hNS : NoVaRangeStraddle va n) :
    MemWritePPremise u va n acc pair v := by
  have hp : pair = true := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := hQ; exact h
  subst hp
  by_cases hIn : inQuantity16 va n
  · exact memWritePPremise_pairInQuantity hW ha64 hB hM hI v hQ hIn
  · cases hAl : Mem.Store.isAligned va (n / 2)
    · unfold MemWritePPremise
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, writePByteCross_body hB hM hI hQ hAl hIn hNS⟩)))
    · unfold MemWritePPremise
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, writePairCross_body hB hM hI hQ hAl hIn hNS⟩)))

/-- **Gap 5 closer (`.writeP`)**: `memStoreArgs`'s `.writeP` part from the gap context, as `memWriteArgs_of_gapCtx`. -/
theorem memWritePArgs_of_gapCtx {W : Footprint} (hW : WriteFpOK W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hC : GapCtx W sX) (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u)
    (hNS : ∀ va n acc pair v, PartTakenQ u (.mem (.writeP va n acc pair v)) → NoVaRangeStraddle va n) :
    ∀ va n acc pair v, PartTakenQ u (.mem (.writeP va n acc pair v)) → MemWritePPremise u va n acc pair v := by
  intro va n acc pair v hQ
  obtain ⟨_, _, _, _, _, _, _, H, hReach⟩ := hC.reach
  exact memWritePPremise_of_writePQ hW ha64 hB (memPremises_reachExec H hReach H.memCfg) hI v (writePQ_of hI hQ)
    (hNS va n acc pair v hQ)

end

end IsaWitness.Std.Cycle.Proof
