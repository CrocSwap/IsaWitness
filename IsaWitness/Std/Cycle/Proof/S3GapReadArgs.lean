/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Std.Cycle.Proof.S3GapAtomicArgs
import all IsaWitness.Std.Cycle.Proof.S3AtomicCall
import all IsaWitness.Std.Cycle.Proof.S3MemPremises
import all IsaWitness.Std.Cycle.Proof.S3ReadCrossValue
public import IsaWitness.Std.Arch.Fetch.FetchWord
public import IsaWitness.Std.Arch.Fetch.FetchTransport
public import IsaWitness.Std.Arch.Memory.Internal.StoreUnaligned
public import IsaWitness.Std.Arch.Memory.Internal.ReadPlanBranches
public import IsaWitness.Std.Cycle.Proof.S3ReadTagFree

/-! # Gap 4 (`memReadArgs`): `MemReadPremise` from the invariant, single-quantity and exclusive reads

At a call state `u` with `ExecInvW W sX u` under `DataMemoryBacked sX` and `MemPremises sX`, the read clause of
`PartTakenQ` (decision 106: the access-descriptor fields of the call, stated relative to `u`) gives:

* `quantityBacked_of_execInvW`: an access inside one 16-byte quantity has non-MMIO, present bytes below `2^56`
  (the quantity stays in its 4 KiB page, `takenInv_pageBacked`).
* `memReadPremise_inQuantity`: disjunct 1 of `MemReadPremise` (plain unordered read in one quantity).
* `memReadPremise_exclusive`: disjunct 4 (`ExclReadArgs`, exclusive GPR read).
* `memReadPremise_ordered`: disjunct 3 (ordered read, not the ASIMD halves split).
* `memReadPremise_simdHalves`: disjunct 5 (16-byte ASIMD read on an 8-byte boundary).
* `memReadPremise_simdMid`: disjunct 6 (ordered 16-byte ASIMD read at 8 mod 16, decision 106 b1).
* `memReadPremise_of_readQ`: all of them by cases.
* `memReadPremise_crossing`: disjunct 2 (plain unordered read crossing a 16-byte quantity), under
  `NoVaRangeStraddle va n` (its bytes share VA bit 55, so one walk configuration; decision 110).

The read clause's fields are taken here as hypotheses `ReadQ u n acc`, in the exact text sent to l6-2 for
`S3TakenQ.lean` (decision 106); once that lands, `ReadQ` is the clause itself. -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Translate

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- The `.read` clause of `PartTakenQ` (decision 106, Proposal A). -/
@[expose] def ReadQ (u : IsaWitness.Std.State) (n : Nat) (acc : AccessDescriptor) : Prop :=
  (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
  (acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) ∧ acc.write = false ∧ acc.read = true ∧
  acc.atomicop = false ∧ acc.rcw = false ∧
  (acc.el = u.regs.PSTATE.EL ∨ acc.el = EL0) ∧ (acc.ss = Mem.security0 u.regs ∨ acc.ss = SecurityState.SS_NonSecure) ∧ (acc.transactional = Mem.tmeFlag u.regs ∨ acc.transactional = false) ∧
  acc.nonfault = false ∧ acc.firstfault = false ∧ acc.ls64 = false ∧ acc.tagaccess = false ∧
  acc.a32lsmd = false ∧ (acc.exclusive = true → acc.acctype = .AccessType_GPR)

/-- An access inside one 16-byte quantity: its bytes are RAM, present after the walk's own update, below `2^56`. -/
theorem quantityBacked_of_execInvW {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u) {va : BitVec 64} {c : Translate.Cfg}
    (hcfg : Translate.cfgAt u va = some c) {a : Translate.Access} (hf : a.fetch = false) {n : Nat}
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hQ : inQuantity16 va n) :
    ∀ alt ∈ (Translate.translate c (Translate.memOf u) a va).alts,
      ∀ pa at' g p, alt.outcome = .ok pa at' g p →
        (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ∀ i < n, ((Translate.applyUpdate c.ee u.mem alt.update).get? (pa + i)).isSome := by
  intro alt halt pa at' g p hok
  have hpage := page_of_quantity width hQ halt hok
  have hoff : pa % 4096 + n ≤ 4096 := by
    have h := hpage (n - 1) (by omega)
    omega
  exact takenInv_pageBacked hB (takenInv_of_execInvW hI) hcfg (hI.1.1.2.2.2.2.1 va) hf halt hok hoff

/-- The read clause's fixed facts under the invariant: a plain EL0 non-secure GPR / ASIMD data access. -/
theorem readQ_scope {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u) {n : Nat} {acc : AccessDescriptor} (hQ : ReadQ u n acc)
    (va : BitVec 64) : ∃ c : Translate.Cfg, Translate.InScope u va acc c := by
  obtain ⟨_, hTy, _, _, _, _, hEl, hSs, hTx, hNf, hFf, hLs, hTa, hA32, _⟩ := hQ
  obtain ⟨hEl0, hNs, hTx0⟩ := accFixed_of_execInvW hI hEl hSs hTx
  exact inScope_of_execInvW hB hI va acc hEl0 hNs hTy ⟨hTx0, hNf, hFf, hLs, hTa, hA32⟩

private theorem notNV2 {acc : AccessDescriptor}
    (hTy : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) :
    (acc.acctype == AccessType.AccessType_NV2) = false := by
  rcases hTy with h | h <;> rw [h] <;> rfl

private theorem accessOf_fetch {acc : AccessDescriptor} (b : Bool)
    (hTy : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) :
    (Translate.accessOf acc b).fetch = false := by
  unfold Translate.accessOf
  rcases hTy with h | h <;> rw [h] <;> rfl

/-- **Gap 4, disjunct 1**: a plain unordered read inside one 16-byte quantity (not the ASIMD 16-byte halves split). -/
theorem memReadPremise_inQuantity {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} (hQ : ReadQ u n acc)
    (hEx : acc.exclusive = false) (hOrd : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (hIn : inQuantity16 va n)
    (hNoHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) :
    MemReadPremise u va n acc := by
  obtain ⟨c, hSc⟩ := readQ_scope hB hI hQ va
  obtain ⟨hW, hTy, hWr, hRd, hAt, hRcw, -⟩ := hQ
  unfold MemReadPremise
  exact Or.inl ⟨c, hSc, hNoHalves, hW, ⟨hTy, hWr, hRd, hEx, hAt, hRcw⟩, hOrd, hIn,
    memPremises_of_execInvW hB hI hM, bigEndian_false_of_execInvW hB hI _ (notNV2 hTy),
    quantityBacked_of_execInvW hB hI hSc.cfg (accessOf_fetch _ hTy) hW hIn⟩

/-- **Gap 4, disjunct 4**: an exclusive read (`ExclReadArgs`; GPR by the read clause). -/
theorem memReadPremise_exclusive {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} (hQ : ReadQ u n acc) (hEx : acc.exclusive = true) :
    MemReadPremise u va n acc := by
  obtain ⟨c, hSc⟩ := readQ_scope hB hI hQ va
  obtain ⟨hW, hTy, -, -, -, hRcw, -, -, -, -, -, -, -, -, hExG⟩ := hQ
  unfold MemReadPremise
  refine Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hSc, hExG hEx, hEx, hRcw, memPremises_of_execInvW hB hI hM,
    bigEndian_false_of_execInvW hB hI _ (notNV2 hTy), hW, fun hIn => ?_⟩)))
  intro alt halt pa a g p hok
  obtain ⟨hmm, hlt, hsome⟩ :=
    quantityBacked_of_execInvW hB hI hSc.cfg (accessOf_fetch _ hTy) hW hIn alt halt pa a g p hok
  exact ⟨hmm, hlt, fun i hi => Option.isSome_iff_exists.mp (hsome i hi)⟩

/-- The bytes `va .. va+n-1` of an access share VA bit 55 (the TTBR0 / TTBR1 range select), so `cfgAt` picks one
walk configuration for all of them (decision 110). -/
@[expose] def NoVaRangeStraddle (va : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, (va + BitVec.ofNat 64 i).getLsbD 55 = va.getLsbD 55

/-- The lanes' own walk updates keep `TakenInv` (each is `takenInv_update_at` under the shared configuration). -/
theorem takenInv_walkUpdated {W : Footprint} {sX u : IsaWitness.Std.State} (hI : ExecInvW W sX u)
    {c : Translate.Cfg} {acc : AccessDescriptor} {va : BitVec 64} {n : Nat}
    (hcfgs : ∀ j < n, Translate.cfgAt sX (va + BitVec.ofNat 64 j) = some c)
    {m : Std.ExtHashMap Nat (BitVec 8)} (hw : Translate.Proof.WalkUpdated c acc va n u.mem m) :
    TakenInv sX { u with mem := m } := by
  apply hw (fun m => TakenInv sX { u with mem := m })
  · exact takenInv_of_execInvW hI
  · intro x y hx hstep
    obtain ⟨aligned, j, hj, alt, hmem, rfl⟩ := hstep
    cases hu : alt.update with
    | none => simpa [Translate.applyUpdate, hu] using hx
    | some up =>
      exact takenInv_update_at hx (hcfgs j hj) (e' := { u with mem := Translate.applyUpdate c.ee x (some up) })
        hmem hu rfl rfl

/-- Under `NoVaRangeStraddle`, every byte of the access has the configuration of `va`, at `u` and at `sX`. -/
theorem straddle_cfgs {W : Footprint} {sX u : IsaWitness.Std.State} (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {c : Translate.Cfg} (hcfg : Translate.cfgAt u va = some c)
    (hNS : NoVaRangeStraddle va n) :
    (∀ j < n, Translate.cfgAt u (va + BitVec.ofNat 64 j) = some c) ∧
      ∀ j < n, Translate.cfgAt sX (va + BitVec.ofNat 64 j) = some c :=
  ⟨fun j hj => (cfgAt_sameVARange u _ _ (hNS j hj)).trans hcfg,
   fun j hj => (hI.1.1.2.2.2.2.1 _).symm.trans ((cfgAt_sameVARange u _ _ (hNS j hj)).trans hcfg)⟩

/-- Every byte of a non-straddling access is in scope under the configuration of `va`. -/
theorem readQ_scopes {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u) {n : Nat} {acc : AccessDescriptor} (hQ : ReadQ u n acc)
    {va : BitVec 64} {c : Translate.Cfg} (hcfgs : ∀ j < n, Translate.cfgAt u (va + BitVec.ofNat 64 j) = some c) :
    ∀ i < n, Translate.InScope u (va + BitVec.ofNat 64 i) acc c := by
  intro i hi
  obtain ⟨c', hSc'⟩ := readQ_scope hB hI hQ (va + BitVec.ofNat 64 i)
  have := Option.some.inj (hSc'.cfg.symm.trans (hcfgs i hi))
  subst this
  exact hSc'

/-- The per-byte backing of a crossing read: each byte, translated in a memory reached by the lanes' own walk
updates, is RAM, present after its walk's update, below `2^56`. -/
theorem crossBacking {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Translate.Cfg} (hTy : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (hcfgsX : ∀ j < n, Translate.cfgAt sX (va + BitVec.ofNat 64 j) = some c)
    (hcfgsU : ∀ j < n, Translate.cfgAt u (va + BitVec.ofNat 64 j) = some c) :
    ∀ i < n, ∀ aligned (t : IsaWitness.Std.State), t.regs = u.regs →
      Translate.Proof.CrossingReadMemory u c acc va n t.mem →
      Translate.Proof.WalkUpdated c acc va n u.mem t.mem →
      ∀ alt ∈ (Translate.translate c (Translate.memOf t) (Translate.accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ k < 1, Translate.isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
            Kit.Closure.UserOnly.ReadBacked 1 pa { t with mem := Translate.applyUpdate c.ee t.mem alt.update } := by
  intro i hi aligned t _ _ hwalk alt halt pa attrs ng gp hok
  have hTI := takenInv_walkUpdated hI hcfgsX hwalk
  have hcfgT : Translate.cfgAt { u with mem := t.mem } (va + BitVec.ofNat 64 i) = some c :=
    Translate.Proof.cfgAt_some_of_regs (hcfgsU i hi) rfl
  obtain ⟨hmm, hlt, hsome⟩ := takenInv_pageBacked hB hTI hcfgT (hcfgT.trans (hcfgsX i hi).symm)
    (accessOf_fetch aligned hTy) halt hok (n := 1) (by omega)
  exact ⟨hmm, hlt, fun k hk => Option.isSome_iff_exists.mp (hsome k hk)⟩

private theorem width_of_cross {va : BitVec 64} {n : Nat} (hW : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (hCross : ¬ inQuantity16 va n) : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by
  rcases hW with rfl | h | h | h | h
  · exact absurd (inQuantity16_of (by omega) (by omega)) hCross
  all_goals simp [h]

private theorem misaligned_of_cross {va : BitVec 64} {n : Nat} (hW : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (hCross : ¬ inQuantity16 va n) : IsAligned__1 va (n : Int) = false := by
  apply isAligned1_false va n hW
  cases h : isAligned va n
  · rfl
  · exact absurd (inQuantity16_of_aligned hW h) hCross

/-- **Gap 4, disjunct 2**: a plain unordered read crossing a 16-byte quantity, its bytes in one VA range. -/
theorem memReadPremise_crossing {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} (hQ : ReadQ u n acc)
    (hEx : acc.exclusive = false) (hOrd : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (hCross : ¬ inQuantity16 va n) (hNS : NoVaRangeStraddle va n)
    (hNoHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) :
    MemReadPremise u va n acc := by
  obtain ⟨c, hSc⟩ := readQ_scope hB hI hQ va
  obtain ⟨hcfgsU, hcfgsX⟩ := straddle_cfgs hI hSc.cfg hNS
  have hScs := readQ_scopes hB hI hQ hcfgsU
  obtain ⟨hW, hTy, hWr, hRd, hAt, hRcw, -⟩ := hQ
  unfold MemReadPremise
  exact Or.inr (Or.inl ⟨c, hSc, hScs, hNoHalves, ⟨hTy, hWr, hRd, hEx, hAt, hRcw⟩,
    memPremises_of_execInvW hB hI hM, hOrd, width_of_cross hW hCross, misaligned_of_cross hW hCross, hCross,
    crossBacking hB hI hTy hcfgsX hcfgsU⟩)

/-- **Gap 4, disjunct 3**: an ordered (acquire) read, outside the ASIMD 16-byte halves split; crossing reads
under `NoVaRangeStraddle`. -/
theorem memReadPremise_ordered {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} (hQ : ReadQ u n acc)
    (hEx : acc.exclusive = false) (hOrd : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (hNS : NoVaRangeStraddle va n)
    (hNoHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) :
    MemReadPremise u va n acc := by
  obtain ⟨c, hSc⟩ := readQ_scope hB hI hQ va
  obtain ⟨hcfgsU, hcfgsX⟩ := straddle_cfgs hI hSc.cfg hNS
  have hScs := readQ_scopes hB hI hQ hcfgsU
  obtain ⟨hW, hTy, hWr, hRd, hAt, hRcw, -⟩ := hQ
  unfold MemReadPremise
  refine Or.inr (Or.inr (Or.inl ⟨c, hSc, hNoHalves, ⟨hTy, hWr, hRd, hEx, hAt, hRcw⟩, hOrd, hW,
    memPremises_of_execInvW hB hI hM, bigEndian_false_of_execInvW hB hI _ (notNV2 hTy), fun hIn => ?_,
    fun _ => hScs, fun _ => crossBacking hB hI hTy hcfgsX hcfgsU⟩))
  intro alt halt pa a g p hok
  obtain ⟨hmm, hlt, hsome⟩ :=
    quantityBacked_of_execInvW hB hI hSc.cfg (accessOf_fetch _ hTy) hW hIn alt halt pa a g p hok
  exact ⟨hmm, hlt, fun i hi => Option.isSome_iff_exists.mp (hsome i hi)⟩

private theorem half_inQuantity {va : BitVec 64} (h8 : va.toNat % 8 = 0) : inQuantity16 va 8 :=
  inQuantity16_of (by omega) (by omega)

/-- **Gap 4, disjunct 5**: a 16-byte ASIMD read on an 8-byte boundary (the model's two-halves split); an ordered
one is 16-byte aligned (the 8-mod-16 ordered case is decision 106's b1). -/
theorem memReadPremise_simdHalves {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {acc : AccessDescriptor} (hQ : ReadQ u 16 acc)
    (hEx : acc.exclusive = false) (hAs : acc.acctype = .AccessType_ASIMD) (hAl8 : IsAligned__1 va 8 = true)
    (hOrd16 : (acc.acqsc || acc.acqpc || acc.relsc) = true → IsAligned__1 va 16 = true)
    (hNS : NoVaRangeStraddle va 16) :
    MemReadPremise u va 16 acc := by
  obtain ⟨c, hSc⟩ := readQ_scope hB hI hQ va
  obtain ⟨_, hTy, hWr, hRd, hAt, hRcw, hEl, hSs, hTx, hNf, hFf, hLs, hTa, hA32, -⟩ := hQ
  obtain ⟨hEl0, hNs, hTx0⟩ := accFixed_of_execInvW hI hEl hSs hTx
  have h8 : va.toNat % 8 = 0 := by
    have h := (readAlignment_eq va (n := 8) (by simp)).symm.trans hAl8
    unfold isAligned at h
    simpa using h
  have hcfg8 : Translate.cfgAt u (BitVec.addInt va 8) = some c := by
    rw [show BitVec.addInt va 8 = va + BitVec.ofNat 64 8 from addInt_natCast va 8]; exact (straddle_cfgs hI hSc.cfg hNS).1 8 (by omega)
  unfold MemReadPremise
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, c, hSc, ⟨hTy, hWr, hRd, hEx, hAt, hRcw⟩, hAs,
    memPremises_of_execInvW hB hI hM, h8, bigEndian_false_of_execInvW hB hI _ (notNV2 hTy), hOrd16, ?_, ?_⟩))))
  · intro alt halt pa a g p hok
    obtain ⟨hmm, hlt, hsome⟩ := quantityBacked_of_execInvW hB hI hSc.cfg (accessOf_fetch _ hTy)
      (n := 8) (by simp) (half_inQuantity h8) alt halt pa a g p hok
    exact ⟨hmm, hlt, fun i hi => Option.isSome_iff_exists.mp (hsome i hi)⟩
  · intro low t hpost
    have hIt := execInvW_readPostNT hI hSc.cfg hpost
    have hregs : t.regs = u.regs := by obtain ⟨_, _, _, _, _, _, _, hr, _⟩ := hpost; exact hr
    have hcfgT : Translate.cfgAt t (BitVec.addInt va 8) = some c :=
      Translate.Proof.cfgAt_some_of_regs hcfg8 hregs
    obtain ⟨c', hSc'⟩ := inScope_of_execInvW hB hIt (BitVec.addInt va 8) acc hEl0 hNs hTy
      ⟨hTx0, hNf, hFf, hLs, hTa, hA32⟩
    have := Option.some.inj (hSc'.cfg.symm.trans hcfgT)
    subst this
    refine ⟨hSc', fun alt halt pa a g p hok => ?_⟩
    have h8' : (BitVec.addInt va 8).toNat % 8 = 0 := by
      rw [show BitVec.addInt va 8 = va + BitVec.ofNat 64 8 from addInt_natCast va 8, BitVec.toNat_add]
      simp only [BitVec.toNat_ofNat]; omega
    obtain ⟨hmm, hlt, hsome⟩ := quantityBacked_of_execInvW hB hIt hcfgT (accessOf_fetch _ hTy)
      (n := 8) (by simp) (half_inQuantity h8') alt halt pa a g p hok
    exact ⟨hmm, hlt, fun i hi => Option.isSome_iff_exists.mp (hsome i hi)⟩

/-- **b1**: disjunct 6 (`SimdMidReadArgs`, the ordered 16-byte ASIMD read at 8 mod 16, decision 106 b1). -/
theorem memReadPremise_simdMid {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {acc : AccessDescriptor} (hQ : ReadQ u 16 acc)
    (hEx : acc.exclusive = false) (hAs : acc.acctype = .AccessType_ASIMD) (hAl8 : IsAligned__1 va 8 = true)
    (hOrd : (acc.acqsc || acc.acqpc || acc.relsc) = true) (h16 : IsAligned__1 va 16 = false)
    (hNS : NoVaRangeStraddle va 16) :
    MemReadPremise u va 16 acc := by
  obtain ⟨c, hSc⟩ := readQ_scope hB hI hQ va
  obtain ⟨_, hTy, hWr, hRd, hAt, hRcw, hEl, hSs, hTx, hNf, hFf, hLs, hTa, hA32, -⟩ := hQ
  obtain ⟨hEl0, hNs, hTx0⟩ := accFixed_of_execInvW hI hEl hSs hTx
  have h8 : va.toNat % 8 = 0 := by
    have h := (readAlignment_eq va (n := 8) (by simp)).symm.trans hAl8
    unfold isAligned at h
    simpa using h
  have hmid : va.toNat % 16 = 8 := by
    have h := (readAlignment_eq va (n := 16) (by simp)).symm.trans h16
    unfold isAligned at h
    simp only [beq_eq_false_iff_ne, ne_eq] at h
    omega
  have hcfg8 : Translate.cfgAt u (BitVec.addInt va 8) = some c := by
    rw [show BitVec.addInt va 8 = va + BitVec.ofNat 64 8 from addInt_natCast va 8]; exact (straddle_cfgs hI hSc.cfg hNS).1 8 (by omega)
  unfold MemReadPremise
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, c, hmid, hOrd, hSc, ⟨hTy, hWr, hRd, hEx, hAt, hRcw⟩,
    hAs, memPremises_of_execInvW hB hI hM, bigEndian_false_of_execInvW hB hI _ (notNV2 hTy), ?_, ?_⟩)))))
  · intro alt halt pa a g p hok
    obtain ⟨hmm, hlt, hsome⟩ := quantityBacked_of_execInvW hB hI hSc.cfg (accessOf_fetch _ hTy)
      (n := 8) (by simp) (half_inQuantity h8) alt halt pa a g p hok
    exact ⟨hmm, hlt, fun i hi => Option.isSome_iff_exists.mp (hsome i hi)⟩
  · intro low t hpost
    have hIt := execInvW_readPostNT hI hSc.cfg hpost
    have hregs : t.regs = u.regs := by obtain ⟨_, _, _, _, _, _, _, hr, _⟩ := hpost; exact hr
    have hcfgT : Translate.cfgAt t (BitVec.addInt va 8) = some c :=
      Translate.Proof.cfgAt_some_of_regs hcfg8 hregs
    obtain ⟨c', hSc'⟩ := inScope_of_execInvW hB hIt (BitVec.addInt va 8) acc hEl0 hNs hTy
      ⟨hTx0, hNf, hFf, hLs, hTa, hA32⟩
    have := Option.some.inj (hSc'.cfg.symm.trans hcfgT)
    subst this
    refine ⟨hSc', fun alt halt pa a g p hok => ?_⟩
    have h8' : (BitVec.addInt va 8).toNat % 8 = 0 := by
      rw [show BitVec.addInt va 8 = va + BitVec.ofNat 64 8 from addInt_natCast va 8, BitVec.toNat_add]
      simp only [BitVec.toNat_ofNat]; omega
    obtain ⟨hmm, hlt, hsome⟩ := quantityBacked_of_execInvW hB hIt hcfgT (accessOf_fetch _ hTy)
      (n := 8) (by simp) (half_inQuantity h8') alt halt pa a g p hok
    exact ⟨hmm, hlt, fun i hi => Option.isSome_iff_exists.mp (hsome i hi)⟩

/-- **Gap 4 (`memReadArgs`)**: `MemReadPremise` at every read the read clause admits, its bytes in one VA range. -/
theorem memReadPremise_of_readQ {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} (hQ : ReadQ u n acc)
    (hNS : NoVaRangeStraddle va n) :
    MemReadPremise u va n acc := by
  cases hEx : acc.exclusive
  · cases hH : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8)
    · cases hOrd : (acc.acqsc || acc.acqpc || acc.relsc)
      · by_cases hIn : inQuantity16 va n
        · exact memReadPremise_inQuantity hB hM hI hQ hEx hOrd hIn hH
        · exact memReadPremise_crossing hB hM hI hQ hEx hOrd hIn hNS hH
      · exact memReadPremise_ordered hB hM hI hQ hEx hOrd hNS hH
    · simp only [Bool.and_eq_true, beq_iff_eq] at hH
      obtain ⟨⟨hAsB, rfl⟩, hAl8⟩ := hH
      have hAs : acc.acctype = .AccessType_ASIMD := by
        revert hAsB; cases acc.acctype <;> intro h <;> first | rfl | exact absurd h (by decide)
      cases hOrd : (acc.acqsc || acc.acqpc || acc.relsc)
      · exact memReadPremise_simdHalves hB hM hI hQ hEx hAs hAl8 (fun h => by rw [hOrd] at h; cases h) hNS
      · cases h16 : IsAligned__1 va 16
        · exact memReadPremise_simdMid hB hM hI hQ hEx hAs hAl8 hOrd h16 hNS
        · exact memReadPremise_simdHalves hB hM hI hQ hEx hAs hAl8 (fun _ => h16) hNS
  · exact memReadPremise_exclusive hB hM hI hQ hEx

/-! ## `.readP` (`Mem_read__1`, pair or single) -/

/-- The `.readP` clause of `PartTakenQ` (decision 106, Proposal A). -/
@[expose] def ReadPQ (u : IsaWitness.Std.State) (n : Nat) (acc : AccessDescriptor) (pair : Bool) : Prop :=
  (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
  (pair = true → n = 8 ∨ n = 16) ∧
  Mem.Store.DataLoadAcc acc ∧
  (acc.el = u.regs.PSTATE.EL ∨ acc.el = EL0) ∧ (acc.ss = Mem.security0 u.regs ∨ acc.ss = SecurityState.SS_NonSecure) ∧ (acc.transactional = Mem.tmeFlag u.regs ∨ acc.transactional = false) ∧
  acc.nonfault = false ∧ acc.firstfault = false ∧ acc.ls64 = false ∧ acc.tagaccess = false ∧
  acc.a32lsmd = false

/-- The `.readP` shape outside `MemReadPPremise` (decision 113 P4c): an ordered (acquire / release) access other than an
AdvSIMD 16-byte read on an 8-byte boundary aligned to its ordered granule. -/
@[expose] def OrderedOffHalvesP (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (pair : Bool) : Prop :=
  (acc.acqsc || acc.acqpc || acc.relsc) = true ∧
    ¬ (acc.acctype = .AccessType_ASIMD ∧ n = 16 ∧ IsAligned__1 va 8 = true ∧
      IsAligned__1 va (if pair then 8 else 16) = true)

/-- The read clause's fixed facts for `.readP`: a plain EL0 non-secure GPR / ASIMD data access. -/
theorem readPQ_scope {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u) {n : Nat} {acc : AccessDescriptor} {pair : Bool}
    (hQ : ReadPQ u n acc pair) (va : BitVec 64) : ∃ c : Translate.Cfg, Translate.InScope u va acc c := by
  obtain ⟨_, _, hD, hEl, hSs, hTx, hNf, hFf, hLs, hTa, hA32⟩ := hQ
  obtain ⟨hEl0, hNs, hTx0⟩ := accFixed_of_execInvW hI hEl hSs hTx
  exact inScope_of_execInvW hB hI va acc hEl0 hNs hD.data ⟨hTx0, hNf, hFf, hLs, hTa, hA32⟩

/-- `.readP` as a `.read`-clause view (the facts `readQ_scopes` uses). -/
private theorem readQ_of_readPQ {u : IsaWitness.Std.State} {n : Nat} {acc : AccessDescriptor} {pair : Bool}
    (hQ : ReadPQ u n acc pair) (hEx : acc.exclusive = false) : ReadQ u n acc := by
  obtain ⟨hW, _, hD, hEl, hSs, hTx, hNf, hFf, hLs, hTa, hA32⟩ := hQ
  exact ⟨hW, hD.data, hD.write, hD.read, hD.plain.2.1, hD.plain.2.2, hEl, hSs, hTx, hNf, hFf, hLs, hTa, hA32,
    fun h => absurd (hEx ▸ h) (by decide)⟩

private theorem readHalf_of {n : Nat} (h : n = 8 ∨ n = 16) : readHalf n = n / 2 := by
  rcases h with rfl | rfl <;> rfl

/-- The 16-byte AdvSIMD halves arguments, single or pair, for an access whose ordered case is aligned. -/
theorem simdReadArgs_of {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {acc : AccessDescriptor} {pair : Bool} {c : Translate.Cfg} (hSc : Translate.InScope u va acc c)
    (hD : Mem.Store.DataLoadAcc acc) (hAs : acc.acctype = .AccessType_ASIMD) (hAl8 : IsAligned__1 va 8 = true)
    (hOrd : (acc.acqsc || acc.acqpc || acc.relsc) = true → IsAligned__1 va (if pair then 8 else 16) = true)
    (hNS : NoVaRangeStraddle va 16) :
    SimdReadArgs u va acc c pair := by
  have hTy : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD := Or.inr hAs
  have h8 : va.toNat % 8 = 0 := by
    have h := (readAlignment_eq va (n := 8) (by simp)).symm.trans hAl8
    unfold isAligned at h
    simpa using h
  have hcfg8 : Translate.cfgAt u (BitVec.addInt va 8) = some c := by
    rw [show BitVec.addInt va 8 = va + BitVec.ofNat 64 8 from addInt_natCast va 8]
    exact (straddle_cfgs hI hSc.cfg hNS).1 8 (by omega)
  refine ⟨hSc, hD, hAs, memPremises_of_execInvW hB hI hM, h8, bigEndian_false_of_execInvW hB hI _ (notNV2 hTy),
    hOrd, ?_, ?_⟩
  · intro alt halt pa a g p hok
    obtain ⟨hmm, hlt, hsome⟩ := quantityBacked_of_execInvW hB hI hSc.cfg (accessOf_fetch _ hTy)
      (n := 8) (by simp) (half_inQuantity h8) alt halt pa a g p hok
    exact ⟨hmm, hlt, fun i hi => Option.isSome_iff_exists.mp (hsome i hi)⟩
  · intro low t hpost
    have hIt := execInvW_readPostNT hI hSc.cfg hpost
    have hregs : t.regs = u.regs := by obtain ⟨_, _, _, _, _, _, _, hr, _⟩ := hpost; exact hr
    have hcfgT : Translate.cfgAt t (BitVec.addInt va 8) = some c :=
      Translate.Proof.cfgAt_some_of_regs hcfg8 hregs
    obtain ⟨c', hSc'⟩ := inScope_of_execInvW hB hIt (BitVec.addInt va 8) acc hSc.el0 hSc.nonsecure
      (by rcases hSc.kind with h | h | h; exact Or.inl h; (rw [hAs] at h; cases h); exact Or.inr h)
      hSc.plain
    have := Option.some.inj (hSc'.cfg.symm.trans hcfgT)
    subst this
    refine ⟨hSc', fun alt halt pa a g p hok => ?_⟩
    have h8' : (BitVec.addInt va 8).toNat % 8 = 0 := by
      rw [show BitVec.addInt va 8 = va + BitVec.ofNat 64 8 from addInt_natCast va 8, BitVec.toNat_add]
      simp only [BitVec.toNat_ofNat]; omega
    obtain ⟨hmm, hlt, hsome⟩ := quantityBacked_of_execInvW hB hIt hcfgT (accessOf_fetch _ hTy)
      (n := 8) (by simp) (half_inQuantity h8') alt halt pa a g p hok
    exact ⟨hmm, hlt, fun i hi => Option.isSome_iff_exists.mp (hsome i hi)⟩

/-- The pair aligned-half crossing arguments (decision 113 P4a). -/
theorem pairCrossReadArgs_of {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Translate.Cfg} (hSc : Translate.InScope u va acc c)
    (hD : Mem.Store.DataLoadAcc acc) (hW : n = 8 ∨ n = 16) (hAl : isAligned va (n / 2) = true)
    (hCross : ¬ inQuantity16 va n)
    (hNoHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (hNS : NoVaRangeStraddle va n) :
    PairCrossReadArgs u va n acc c := by
  have hTy := hD.data
  have hh := readHalf_of hW
  have hHW : readHalf n = 1 ∨ readHalf n = 2 ∨ readHalf n = 4 ∨ readHalf n = 8 ∨ readHalf n = 16 := by
    rw [hh]; omega
  have hHal : isAligned va (readHalf n) = true := by rw [hh]; exact hAl
  have hq1 := inQuantity16_of_aligned hHW hHal
  have hmod : va.toNat % readHalf n = 0 := by unfold isAligned at hHal; simpa using hHal
  have hcfgH : Translate.cfgAt u (BitVec.addInt va (readHalf n)) = some c := by
    rw [addInt_natCast]
    exact (straddle_cfgs hI hSc.cfg hNS).1 _ (by rw [hh]; omega)
  unfold PairCrossReadArgs
  refine ⟨hSc, hD, memPremises_of_execInvW hB hI hM, hW, hAl, hCross, hNoHalves,
    bigEndian_false_of_execInvW hB hI _ (notNV2 hTy), ?_, ?_⟩
  · intro alt halt pa a g p hok
    obtain ⟨hmm, hlt, hsome⟩ := quantityBacked_of_execInvW hB hI hSc.cfg (accessOf_fetch _ hTy)
      hHW hq1 alt halt pa a g p hok
    exact ⟨hmm, hlt, fun i hi => Option.isSome_iff_exists.mp (hsome i hi)⟩
  · intro low t hpost
    have hIt := execInvW_readPostNT hI hSc.cfg hpost
    have hregs : t.regs = u.regs := by obtain ⟨_, _, _, _, _, _, _, hr, _⟩ := hpost; exact hr
    have hcfgT : Translate.cfgAt t (BitVec.addInt va (readHalf n)) = some c :=
      Translate.Proof.cfgAt_some_of_regs hcfgH hregs
    obtain ⟨c', hSc'⟩ := inScope_of_execInvW hB hIt (BitVec.addInt va (readHalf n)) acc hSc.el0 hSc.nonsecure
      (by rcases hSc.kind with h | h | h; exact Or.inl h; (rcases hTy with k | k <;> rw [k] at h <;> cases h); exact Or.inr h)
      hSc.plain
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
    obtain ⟨hmm, hlt, hsome⟩ := quantityBacked_of_execInvW hB hIt hcfgT (accessOf_fetch _ hTy)
      hHW hq2 alt halt pa a g p hok
    exact ⟨hmm, hlt, fun i hi => Option.isSome_iff_exists.mp (hsome i hi)⟩

/-- **Gap 4 (`memReadArgs`, `.readP`)**: `MemReadPPremise` at every `.readP` the clause admits, its bytes in one VA
range, outside `OrderedOffHalvesP` (decision 113 P4c). -/
theorem memReadPPremise_of_readPQ {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {pair : Bool} (hQ : ReadPQ u n acc pair)
    (hNS : NoVaRangeStraddle va n) (hOff : ¬ OrderedOffHalvesP va n acc pair) :
    MemReadPPremise u va n acc pair := by
  obtain ⟨c, hSc⟩ := readPQ_scope hB hI hQ va
  have hQ' := hQ
  obtain ⟨hW, hPW, hD, -⟩ := hQ'
  have hTy := hD.data
  unfold MemReadPPremise
  by_cases hH : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false
  · by_cases hOrd : (acc.acqsc || acc.acqpc || acc.relsc) = false
    · by_cases hIn : inQuantity16 va n
      · refine Or.inl ⟨c, hSc, hH, hW, hPW, hD, hOrd, hIn, memPremises_of_execInvW hB hI hM,
          bigEndian_false_of_execInvW hB hI _ (notNV2 hTy), ?_⟩
        intro alt halt pa a g p hok
        exact quantityBacked_of_execInvW hB hI hSc.cfg (accessOf_fetch _ hTy) hW hIn alt halt pa a g p hok
      · by_cases hPA : pair = true ∧ isAligned va (n / 2) = true
        · obtain ⟨rfl, hAl⟩ := hPA
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, c, pairCrossReadArgs_of hB hM hI hSc hD (hPW rfl) hAl hIn hH hNS⟩)))
        · obtain ⟨hcfgsU, hcfgsX⟩ := straddle_cfgs hI hSc.cfg hNS
          have hScs := readQ_scopes hB hI (readQ_of_readPQ hQ hD.plain.1) hcfgsU
          have hMis : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false := by
            cases pair
            · simpa only [Bool.false_eq_true, ite_false] using misaligned_of_cross hW hIn
            · simp only [ite_true]
              have hAl : isAligned va (n / 2) = false := by
                cases h : isAligned va (n / 2)
                · rfl
                · exact absurd ⟨rfl, h⟩ hPA
              rcases hPW rfl with rfl | rfl
              · exact (readAlignment_eq va (n := 4) (by simp)).trans hAl
              · exact (readAlignment_eq va (n := 8) (by simp)).trans hAl
          exact Or.inr (Or.inl ⟨c, hSc, hScs, hH, hD, memPremises_of_execInvW hB hI hM, hOrd,
            width_of_cross hW hIn, hMis, hIn, crossBacking hB hI hTy hcfgsX hcfgsU⟩)
    · rw [Bool.not_eq_false] at hOrd
      exact absurd ⟨hOrd, fun ⟨hAs, hn, h8, _⟩ => by
        rw [hAs, hn, h8] at hH; exact absurd hH (by decide)⟩ hOff
  · simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hH
    obtain ⟨⟨hAsB, rfl⟩, hAl8⟩ := hH
    have hAs : acc.acctype = .AccessType_ASIMD := by
      revert hAsB; cases acc.acctype <;> intro h <;> first | rfl | exact absurd h (by decide)
    refine Or.inr (Or.inr (Or.inl ⟨rfl, c, simdReadArgs_of hB hM hI hSc hD hAs hAl8 (fun hOrd => ?_) hNS⟩))
    cases hA : IsAligned__1 va (if pair then 8 else 16)
    · exact absurd ⟨hOrd, fun ⟨_, _, _, h⟩ => by rw [hA] at h; exact absurd h (by decide)⟩ hOff
    · rfl

end

end IsaWitness.Std.Cycle.Proof
