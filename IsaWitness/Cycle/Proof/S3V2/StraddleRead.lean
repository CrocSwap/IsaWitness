/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.Cycle.Proof.S3V2.TakenInv
public import IsaWitness.Cycle.Proof.S3V2.MemArgs
public import IsaWitness.Cycle.Proof.S3V2.MemState
public import IsaWitness.ModelIface.Arch.Interface.S3Straddle
public import IsaWitness.ModelIface.Arch.Interface.Open.DcTranslate
public import IsaWitness.ModelIface.Step.Interface.S3Straddle
public import IsaWitness.ModelIface.Step.Interface.S3MemHelpers
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StorePair
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreProof
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreUnaligned
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Facts
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.PropsWalk
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.Arch.Interface.Facts

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Translate

namespace IsaWitness.Std.Cycle.Proof.S3V2Surge
set_option autoImplicit false
set_option linter.unusedSectionVars false

section ReadProofs
variable
  [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [hDC : IsaWitness.ModelIface.Arch.ArchFacts.Translate.DcTranslate.Open]
  [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
  [hSPr : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
  [hSU : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
  [hSec : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [hMH : IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [hSS : IsaWitness.ModelIface.Step.S3Straddle.Facts]

private theorem readQ_scope' {W : Footprint} {sX u : State}
    (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u) {n : Nat} {acc : AccessDescriptor}
    (hQ : ReadQ u n acc) (va : BitVec 64) : ∃ c : Translate.Cfg, Translate.InScope u va acc c := by
  obtain ⟨_, hTy, _, _, _, _, hEl, hSs, hTx, hNf, hFf, hLs, hTa, hA32, _⟩ := hQ
  obtain ⟨hEl0, hNs, hTx0⟩ := accFixed_of_execInvW' hI hEl hSs hTx
  exact inScope_of_execInvW' hB hI va acc hEl0 hNs hTy ⟨hTx0, hNf, hFf, hLs, hTa, hA32⟩

private theorem notNV2' {acc : AccessDescriptor}
    (hTy : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) :
    (acc.acctype == AccessType.AccessType_NV2) = false := by
  rcases hTy with h | h <;> rw [h] <;> rfl

private theorem accessOf_fetch' {acc : AccessDescriptor} (b : Bool)
    (hTy : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) :
    (Translate.accessOf acc b).fetch = false := by
  unfold Translate.accessOf; rcases hTy with h | h <;> rw [h] <;> rfl

private theorem readQ_scopes' {W : Footprint} {sX u : State}
    (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u) {n : Nat} {acc : AccessDescriptor}
    (hQ : ReadQ u n acc) {va : BitVec 64} {c : Translate.Cfg}
    (hcfgs : ∀ j < n, Translate.cfgAt u (va + BitVec.ofNat 64 j) = some c) :
    ∀ i < n, Translate.InScope u (va + BitVec.ofNat 64 i) acc c := by
  intro i hi
  obtain ⟨c', hSc'⟩ := readQ_scope' hB hI hQ (va + BitVec.ofNat 64 i)
  have := Option.some.inj (hSc'.cfg.symm.trans (hcfgs i hi))
  subst this; exact hSc'

private theorem crossBacking'
    {W : Footprint} {sX u : State} (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Translate.Cfg}
    (hTy : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (hcfgsX : ∀ j < n, Translate.cfgAt sX (va + BitVec.ofNat 64 j) = some c)
    (hcfgsU : ∀ j < n, Translate.cfgAt u (va + BitVec.ofNat 64 j) = some c) :
    ∀ i < n, ∀ aligned (t : State), t.regs = u.regs →
      Translate.Proof.CrossingReadMemory u c acc va n t.mem →
      Translate.Proof.WalkUpdated c acc va n u.mem t.mem →
      ∀ alt ∈ (Translate.translate c (Translate.memOf t) (Translate.accessOf acc aligned)
        (va + BitVec.ofNat 64 i)).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ k < 1, Translate.isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
            Kit.Closure.UserOnly.ReadBacked 1 pa
              { t with mem := Translate.applyUpdate c.ee t.mem alt.update } := by
  intro i hi aligned t _ _ hwalk alt halt pa attrs ng gp hok
  have hTI := takenInv_walkUpdated' hI hcfgsX hwalk
  have hcfgT : Translate.cfgAt { u with mem := t.mem } (va + BitVec.ofNat 64 i) = some c :=
    hFT.cfgAt_some_of_regs (hcfgsU i hi) rfl
  obtain ⟨hmm, hlt, hsome⟩ := takenInv_pageBacked' hB hTI hcfgT (hcfgT.trans (hcfgsX i hi).symm)
    (accessOf_fetch' aligned hTy) halt hok (n := 1) (by omega)
  exact ⟨hmm, hlt, fun k hk => Option.isSome_iff_exists.mp (hsome k hk)⟩

private theorem memReadPremise_inQuantity' {W : Footprint} {sX u : State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} (hQ : ReadQ u n acc)
    (hEx : acc.exclusive = false) (hOrd : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (hIn : inQuantity16 va n)
    (hNoHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) :
    MemReadPremise u va n acc := by
  obtain ⟨c, hSc⟩ := readQ_scope' hB hI hQ va
  obtain ⟨hW, hTy, hWr, hRd, hAt, hRcw, -⟩ := hQ
  unfold MemReadPremise
  exact Or.inl ⟨c, hSc, hNoHalves, hW, ⟨hTy, hWr, hRd, hEx, hAt, hRcw⟩, hOrd, hIn,
    memPremises_of_execInvW' hB hI hM, bigEndian_false_of_execInvW' hB hI _ (notNV2' hTy),
    quantityBacked_of_execInvW' hB hI hSc.cfg (accessOf_fetch' _ hTy) hW hIn⟩

private theorem memReadPremise_exclusive' {W : Footprint} {sX u : State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} (hQ : ReadQ u n acc)
    (hEx : acc.exclusive = true) : MemReadPremise u va n acc := by
  obtain ⟨c, hSc⟩ := readQ_scope' hB hI hQ va
  obtain ⟨hW, hTy, -, -, -, hRcw, -, -, -, -, -, -, -, -, hExG⟩ := hQ
  unfold MemReadPremise
  refine Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hSc, hExG hEx, hEx, hRcw,
    memPremises_of_execInvW' hB hI hM, bigEndian_false_of_execInvW' hB hI _ (notNV2' hTy),
    hW, fun hIn => ?_⟩)))
  intro alt halt pa a g p hok
  obtain ⟨hmm, hlt, hsome⟩ :=
    quantityBacked_of_execInvW' hB hI hSc.cfg (accessOf_fetch' _ hTy) hW hIn alt halt pa a g p hok
  exact ⟨hmm, hlt, fun i hi => Option.isSome_iff_exists.mp (hsome i hi)⟩

private theorem memReadPremise_crossing'
    {W : Footprint} {sX u : State} (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX)
    (hI : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    (hQ : ReadQ u n acc) (hEx : acc.exclusive = false)
    (hOrd : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (hCross : ¬ inQuantity16 va n) (hNS : NoVaRangeStraddle' va n)
    (hNoHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) :
    MemReadPremise u va n acc := by
  obtain ⟨c, hSc⟩ := readQ_scope' hB hI hQ va
  obtain ⟨hcfgsU, hcfgsX⟩ := straddle_cfgs' hI hSc.cfg hNS
  have hScs := readQ_scopes' hB hI hQ hcfgsU
  obtain ⟨hW, hTy, hWr, hRd, hAt, hRcw, -⟩ := hQ
  unfold MemReadPremise
  exact Or.inr (Or.inl ⟨c, hSc, hScs, hNoHalves, ⟨hTy, hWr, hRd, hEx, hAt, hRcw⟩,
    memPremises_of_execInvW' hB hI hM, hOrd, width_of_cross' hW hCross,
    misaligned_of_cross' hW hCross, hCross, crossBacking' hB hI hTy hcfgsX hcfgsU⟩)

private theorem memReadPremise_ordered'
    {W : Footprint} {sX u : State} (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX)
    (hI : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    (hQ : ReadQ u n acc) (hEx : acc.exclusive = false)
    (hOrd : (acc.acqsc || acc.acqpc || acc.relsc) = true) (hNS : NoVaRangeStraddle' va n)
    (hNoHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) :
    MemReadPremise u va n acc := by
  obtain ⟨c, hSc⟩ := readQ_scope' hB hI hQ va
  obtain ⟨hcfgsU, hcfgsX⟩ := straddle_cfgs' hI hSc.cfg hNS
  have hScs := readQ_scopes' hB hI hQ hcfgsU
  obtain ⟨hW, hTy, hWr, hRd, hAt, hRcw, -⟩ := hQ
  unfold MemReadPremise
  refine Or.inr (Or.inr (Or.inl ⟨c, hSc, hNoHalves, ⟨hTy, hWr, hRd, hEx, hAt, hRcw⟩, hOrd, hW,
    memPremises_of_execInvW' hB hI hM, bigEndian_false_of_execInvW' hB hI _ (notNV2' hTy),
    fun hIn => ?_, fun _ => hScs, fun _ => crossBacking' hB hI hTy hcfgsX hcfgsU⟩))
  intro alt halt pa a g p hok
  obtain ⟨hmm, hlt, hsome⟩ :=
    quantityBacked_of_execInvW' hB hI hSc.cfg (accessOf_fetch' _ hTy) hW hIn alt halt pa a g p hok
  exact ⟨hmm, hlt, fun i hi => Option.isSome_iff_exists.mp (hsome i hi)⟩

private theorem memReadPremise_simdHalves'
    {W : Footprint} {sX u : State} (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX)
    (hI : ExecInvW W sX u) {va : BitVec 64} {acc : AccessDescriptor} (hQ : ReadQ u 16 acc)
    (hEx : acc.exclusive = false) (hAs : acc.acctype = .AccessType_ASIMD)
    (hAl8 : IsAligned__1 va 8 = true)
    (hOrd16 : (acc.acqsc || acc.acqpc || acc.relsc) = true → IsAligned__1 va 16 = true)
    (hNS : NoVaRangeStraddle' va 16) : MemReadPremise u va 16 acc := by
  obtain ⟨c, hSc⟩ := readQ_scope' hB hI hQ va
  obtain ⟨_, hTy, hWr, hRd, hAt, hRcw, hEl, hSs, hTx, hNf, hFf, hLs, hTa, hA32, -⟩ := hQ
  obtain ⟨hEl0, hNs, hTx0⟩ := accFixed_of_execInvW' hI hEl hSs hTx
  have h8 : va.toNat % 8 = 0 := by
    have h := (readAlignment_eq' va (n := 8) (by simp)).symm.trans hAl8
    unfold isAligned at h; simpa using h
  have hcfg8 : Translate.cfgAt u (BitVec.addInt va 8) = some c := by
    rw [show BitVec.addInt va 8 = va + BitVec.ofNat 64 8 from hSP.addInt_natCast va 8]
    exact (straddle_cfgs' hI hSc.cfg hNS).1 8 (by omega)
  have hcfgX : Translate.cfgAt sX va = some c := (hI.1.1.2.2.2.2.1 va).symm.trans hSc.cfg
  unfold MemReadPremise
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, c, hSc, ⟨hTy, hWr, hRd, hEx, hAt, hRcw⟩,
    hAs, memPremises_of_execInvW' hB hI hM, h8,
    bigEndian_false_of_execInvW' hB hI _ (notNV2' hTy), hOrd16, ?_, ?_⟩))))
  · intro alt halt pa a g p hok
    obtain ⟨hmm, hlt, hsome⟩ := quantityBacked_of_execInvW' hB hI hSc.cfg (accessOf_fetch' _ hTy)
      (n := 8) (by simp) (half_inQuantity' h8) alt halt pa a g p hok
    exact ⟨hmm, hlt, fun i hi => Option.isSome_iff_exists.mp (hsome i hi)⟩
  · intro low t hpost
    have hTI := takenInv_readPost' hI.1.1.2.2.2.2.2 hcfgX hpost
    have hregs : t.regs = u.regs := by obtain ⟨_, _, _, _, _, _, _, hr, _⟩ := hpost; exact hr
    have hcfgT : Translate.cfgAt t (BitVec.addInt va 8) = some c :=
      hFT.cfgAt_some_of_regs hcfg8 hregs
    obtain ⟨c', hSc'⟩ := inScope_of_sameRegs_takenInv' hB hI hregs hTI (BitVec.addInt va 8) acc
      hEl0 hNs hTy ⟨hTx0, hNf, hFf, hLs, hTa, hA32⟩
    have := Option.some.inj (hSc'.cfg.symm.trans hcfgT)
    subst this
    refine ⟨hSc', fun alt halt pa a g p hok => ?_⟩
    have h8' : (BitVec.addInt va 8).toNat % 8 = 0 := by
      rw [show BitVec.addInt va 8 = va + BitVec.ofNat 64 8 from hSP.addInt_natCast va 8,
        BitVec.toNat_add]
      simp only [BitVec.toNat_ofNat]; omega
    obtain ⟨hmm, hlt, hsome⟩ := quantityBacked_of_sameRegs_takenInv' hB hI hregs hTI hcfgT
      (accessOf_fetch' _ hTy) (n := 8) (by simp) (half_inQuantity' h8') alt halt pa a g p hok
    exact ⟨hmm, hlt, fun i hi => Option.isSome_iff_exists.mp (hsome i hi)⟩

private theorem memReadPremise_simdMid'
    {W : Footprint} {sX u : State} (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX)
    (hI : ExecInvW W sX u) {va : BitVec 64} {acc : AccessDescriptor} (hQ : ReadQ u 16 acc)
    (hEx : acc.exclusive = false) (hAs : acc.acctype = .AccessType_ASIMD)
    (hAl8 : IsAligned__1 va 8 = true) (hOrd : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (h16 : IsAligned__1 va 16 = false) (hNS : NoVaRangeStraddle' va 16) :
    MemReadPremise u va 16 acc := by
  obtain ⟨c, hSc⟩ := readQ_scope' hB hI hQ va
  obtain ⟨_, hTy, hWr, hRd, hAt, hRcw, hEl, hSs, hTx, hNf, hFf, hLs, hTa, hA32, -⟩ := hQ
  obtain ⟨hEl0, hNs, hTx0⟩ := accFixed_of_execInvW' hI hEl hSs hTx
  have h8 : va.toNat % 8 = 0 := by
    have h := (readAlignment_eq' va (n := 8) (by simp)).symm.trans hAl8
    unfold isAligned at h; simpa using h
  have hmid : va.toNat % 16 = 8 := by
    have h := (readAlignment_eq' va (n := 16) (by simp)).symm.trans h16
    unfold isAligned at h; simp only [beq_eq_false_iff_ne, ne_eq] at h; omega
  have hcfg8 : Translate.cfgAt u (BitVec.addInt va 8) = some c := by
    rw [show BitVec.addInt va 8 = va + BitVec.ofNat 64 8 from hSP.addInt_natCast va 8]
    exact (straddle_cfgs' hI hSc.cfg hNS).1 8 (by omega)
  have hcfgX : Translate.cfgAt sX va = some c := (hI.1.1.2.2.2.2.1 va).symm.trans hSc.cfg
  unfold MemReadPremise
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, c, hmid, hOrd, hSc,
    ⟨hTy, hWr, hRd, hEx, hAt, hRcw⟩, hAs, memPremises_of_execInvW' hB hI hM,
    bigEndian_false_of_execInvW' hB hI _ (notNV2' hTy), ?_, ?_⟩)))))
  · intro alt halt pa a g p hok
    obtain ⟨hmm, hlt, hsome⟩ := quantityBacked_of_execInvW' hB hI hSc.cfg (accessOf_fetch' _ hTy)
      (n := 8) (by simp) (half_inQuantity' h8) alt halt pa a g p hok
    exact ⟨hmm, hlt, fun i hi => Option.isSome_iff_exists.mp (hsome i hi)⟩
  · intro low t hpost
    have hTI := takenInv_readPost' hI.1.1.2.2.2.2.2 hcfgX hpost
    have hregs : t.regs = u.regs := by obtain ⟨_, _, _, _, _, _, _, hr, _⟩ := hpost; exact hr
    have hcfgT : Translate.cfgAt t (BitVec.addInt va 8) = some c :=
      hFT.cfgAt_some_of_regs hcfg8 hregs
    obtain ⟨c', hSc'⟩ := inScope_of_sameRegs_takenInv' hB hI hregs hTI (BitVec.addInt va 8) acc
      hEl0 hNs hTy ⟨hTx0, hNf, hFf, hLs, hTa, hA32⟩
    have := Option.some.inj (hSc'.cfg.symm.trans hcfgT)
    subst this
    refine ⟨hSc', fun alt halt pa a g p hok => ?_⟩
    have h8' : (BitVec.addInt va 8).toNat % 8 = 0 := by
      rw [show BitVec.addInt va 8 = va + BitVec.ofNat 64 8 from hSP.addInt_natCast va 8,
        BitVec.toNat_add]
      simp only [BitVec.toNat_ofNat]; omega
    obtain ⟨hmm, hlt, hsome⟩ := quantityBacked_of_sameRegs_takenInv' hB hI hregs hTI hcfgT
      (accessOf_fetch' _ hTy) (n := 8) (by simp) (half_inQuantity' h8') alt halt pa a g p hok
    exact ⟨hmm, hlt, fun i hi => Option.isSome_iff_exists.mp (hsome i hi)⟩

private theorem memReadPremise_of_readQ'
    {W : Footprint} {sX u : State} (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX)
    (hI : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    (hQ : ReadQ u n acc) (hNS : NoVaRangeStraddle' va n) : MemReadPremise u va n acc := by
  cases hEx : acc.exclusive
  · cases hH : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8)
    · cases hOrd : (acc.acqsc || acc.acqpc || acc.relsc)
      · by_cases hIn : inQuantity16 va n
        · exact memReadPremise_inQuantity' hB hM hI hQ hEx hOrd hIn hH
        · exact memReadPremise_crossing' hB hM hI hQ hEx hOrd hIn hNS hH
      · exact memReadPremise_ordered' hB hM hI hQ hEx hOrd hNS hH
    · simp only [Bool.and_eq_true, beq_iff_eq] at hH
      obtain ⟨⟨hAsB, rfl⟩, hAl8⟩ := hH
      have hAs : acc.acctype = .AccessType_ASIMD := by
        revert hAsB; cases acc.acctype <;> intro h <;> first | rfl | exact absurd h (by decide)
      cases hOrd : (acc.acqsc || acc.acqpc || acc.relsc)
      · exact memReadPremise_simdHalves' hB hM hI hQ hEx hAs hAl8
          (fun h => by rw [hOrd] at h; cases h) hNS
      · cases h16 : IsAligned__1 va 16
        · exact memReadPremise_simdMid' hB hM hI hQ hEx hAs hAl8 hOrd h16 hNS
        · exact memReadPremise_simdHalves' hB hM hI hQ hEx hAs hAl8 (fun _ => h16) hNS
  · exact memReadPremise_exclusive' hB hM hI hQ hEx

private theorem simdReadArgs_straddle' {W : Footprint} {sX u : State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {acc : AccessDescriptor} {pair : Bool} {c : Translate.Cfg}
    (hSc : Translate.InScope u va acc c)
    (hF : ∀ (m : Translate.PhysMem) aligned,
      ∀ alt ∈ (Translate.translate c m (Translate.accessOf acc aligned) va).alts,
        ∃ kind level, alt.outcome = .fault kind level)
    (hD : Mem.Store.DataLoadAcc acc) (hAs : acc.acctype = .AccessType_ASIMD)
    (hAl8 : IsAligned__1 va 8 = true)
    (hOrd : (acc.acqsc || acc.acqpc || acc.relsc) = true →
      IsAligned__1 va (if pair then 8 else 16) = true) :
    SimdReadArgs u va acc c pair := by
  have hTy : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD := Or.inr hAs
  have h8 : va.toNat % 8 = 0 := by
    have h := (readAlignment_eq' va (n := 8) (by simp)).symm.trans hAl8
    unfold isAligned at h; simpa using h
  refine ⟨hSc, hD, hAs, memPremises_of_execInvW' hB hI hM, h8,
    bigEndian_false_of_execInvW' hB hI _ (notNV2' hTy), hOrd, ?_,
    fun low t hpost => (readPost_false' hF hpost).elim⟩
  intro alt halt pa a g p hok
  obtain ⟨hmm, hlt, hsome⟩ := quantityBacked_of_execInvW' hB hI hSc.cfg (accessOf_fetch' _ hTy)
    (n := 8) (by simp) (half_inQuantity' h8) alt halt pa a g p hok
  exact ⟨hmm, hlt, fun i hi => Option.isSome_iff_exists.mp (hsome i hi)⟩

private theorem simdMidReadArgs_straddle' {W : Footprint} {sX u : State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {acc : AccessDescriptor} {c : Translate.Cfg}
    (hSc : Translate.InScope u va acc c)
    (hF : ∀ (m : Translate.PhysMem) aligned,
      ∀ alt ∈ (Translate.translate c m (Translate.accessOf acc aligned) va).alts,
        ∃ kind level, alt.outcome = .fault kind level)
    (hD : Mem.Store.DataLoadAcc acc) (hAs : acc.acctype = .AccessType_ASIMD)
    (hAl8 : IsAligned__1 va 8 = true) (hOrd : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (h16 : IsAligned__1 va 16 = false) : SimdMidReadArgs u va acc c := by
  have hTy : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD := Or.inr hAs
  have h8 : va.toNat % 8 = 0 := by
    have h := (readAlignment_eq' va (n := 8) (by simp)).symm.trans hAl8
    unfold isAligned at h; simpa using h
  have hmid : va.toNat % 16 = 8 := by
    have h := (readAlignment_eq' va (n := 16) (by simp)).symm.trans h16
    unfold isAligned at h; simp only [beq_eq_false_iff_ne, ne_eq] at h; omega
  refine ⟨hmid, hOrd, hSc, hD, hAs, memPremises_of_execInvW' hB hI hM,
    bigEndian_false_of_execInvW' hB hI _ (notNV2' hTy), ?_,
    fun low t hpost => (readPost_false' hF hpost).elim⟩
  intro alt halt pa a g p hok
  obtain ⟨hmm, hlt, hsome⟩ := quantityBacked_of_execInvW' hB hI hSc.cfg (accessOf_fetch' _ hTy)
    (n := 8) (by simp) (half_inQuantity' h8) alt halt pa a g p hok
  exact ⟨hmm, hlt, fun i hi => Option.isSome_iff_exists.mp (hsome i hi)⟩

/-- D903 (8/11): closes `S3V2Top.Leaves.memReadPremise_of_readQ_any`. -/
theorem memReadPremise_of_readQ_any_pf
 :
    S3V2F.memReadPremise_of_readQ_any := by
  intro W sX u hB hM hI va n acc hQ
  by_cases hNS : NoVaRangeStraddle' va n
  · exact memReadPremise_of_readQ' hB hM hI hQ hNS
  obtain ⟨c, hSc⟩ := readQ_scope' hB hI hQ va
  obtain ⟨hn1, hn16⟩ := width_bounds' hQ.1
  have hCr : ¬ inQuantity16 va n := fun hIn => hNS (noStraddle_of_inQuantity' hIn hn1 hn16)
  have hF := faults_of' hI hSc hn16 hNS
  cases hEx : acc.exclusive
  · obtain ⟨hW, hTy, hWr, hRd, hAt, hRcw, -⟩ := hQ
    have hD : Mem.Store.DataLoadAcc acc := ⟨hTy, hWr, hRd, hEx, hAt, hRcw⟩
    cases hH : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8)
    · unfold MemReadPremise
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, hSc, hF, hH, hD,
        memPremises_of_execInvW' hB hI hM, hW, hCr⟩)))))
    · simp only [Bool.and_eq_true, beq_iff_eq] at hH
      obtain ⟨⟨hAsB, rfl⟩, hAl8⟩ := hH
      have hAs : acc.acctype = .AccessType_ASIMD := by
        revert hAsB; cases acc.acctype <;> intro h <;> first | rfl | exact absurd h (by decide)
      unfold MemReadPremise
      cases hOrd : (acc.acqsc || acc.acqpc || acc.relsc)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, c,
          simdReadArgs_straddle' hB hM hI hSc hF hD hAs hAl8
            (fun h => by rw [hOrd] at h; cases h)⟩))))
      · cases h16 : IsAligned__1 va 16
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, c,
            simdMidReadArgs_straddle' hB hM hI hSc hF hD hAs hAl8 hOrd h16⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, c,
            simdReadArgs_straddle' hB hM hI hSc hF hD hAs hAl8 (fun _ => h16)⟩))))
  · exact memReadPremise_exclusive' hB hM hI hQ hEx

private def OrderedOffHalvesP' (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (pair : Bool) :
    Prop :=
  (acc.acqsc || acc.acqpc || acc.relsc) = true ∧
    ¬ (acc.acctype = .AccessType_ASIMD ∧ n = 16 ∧ IsAligned__1 va 8 = true ∧
      IsAligned__1 va (if pair then 8 else 16) = true)

private theorem readPQ_scope' {W : Footprint} {sX u : State}
    (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u) {n : Nat} {acc : AccessDescriptor}
    {pair : Bool} (hQ : ReadPQ u n acc pair) (va : BitVec 64) :
    ∃ c : Translate.Cfg, Translate.InScope u va acc c := by
  obtain ⟨_, _, hD, hEl, hSs, hTx, hNf, hFf, hLs, hTa, hA32⟩ := hQ
  obtain ⟨hEl0, hNs, hTx0⟩ := accFixed_of_execInvW' hI hEl hSs hTx
  exact inScope_of_execInvW' hB hI va acc hEl0 hNs hD.data ⟨hTx0, hNf, hFf, hLs, hTa, hA32⟩

private theorem readQ_of_readPQ' {u : State} {n : Nat} {acc : AccessDescriptor} {pair : Bool}
    (hQ : ReadPQ u n acc pair) (hEx : acc.exclusive = false) : ReadQ u n acc := by
  obtain ⟨hW, _, hD, hEl, hSs, hTx, hNf, hFf, hLs, hTa, hA32⟩ := hQ
  exact ⟨hW, hD.data, hD.write, hD.read, hD.plain.2.1, hD.plain.2.2, hEl, hSs, hTx, hNf, hFf,
    hLs, hTa, hA32, fun h => absurd (hEx ▸ h) (by decide)⟩

private theorem simdReadArgs_of'
    {W : Footprint} {sX u : State} (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX)
    (hI : ExecInvW W sX u) {va : BitVec 64} {acc : AccessDescriptor} {pair : Bool}
    {c : Translate.Cfg} (hSc : Translate.InScope u va acc c) (hD : Mem.Store.DataLoadAcc acc)
    (hAs : acc.acctype = .AccessType_ASIMD) (hAl8 : IsAligned__1 va 8 = true)
    (hOrd : (acc.acqsc || acc.acqpc || acc.relsc) = true →
      IsAligned__1 va (if pair then 8 else 16) = true)
    (hNS : NoVaRangeStraddle' va 16) : SimdReadArgs u va acc c pair := by
  have hTy : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD := Or.inr hAs
  have h8 : va.toNat % 8 = 0 := by
    have h := (readAlignment_eq' va (n := 8) (by simp)).symm.trans hAl8
    unfold isAligned at h; simpa using h
  have hcfg8 : Translate.cfgAt u (BitVec.addInt va 8) = some c := by
    rw [show BitVec.addInt va 8 = va + BitVec.ofNat 64 8 from hSP.addInt_natCast va 8]
    exact (straddle_cfgs' hI hSc.cfg hNS).1 8 (by omega)
  have hcfgX : Translate.cfgAt sX va = some c := (hI.1.1.2.2.2.2.1 va).symm.trans hSc.cfg
  refine ⟨hSc, hD, hAs, memPremises_of_execInvW' hB hI hM, h8,
    bigEndian_false_of_execInvW' hB hI _ (notNV2' hTy), hOrd, ?_, ?_⟩
  · intro alt halt pa a g p hok
    obtain ⟨hmm, hlt, hsome⟩ := quantityBacked_of_execInvW' hB hI hSc.cfg (accessOf_fetch' _ hTy)
      (n := 8) (by simp) (half_inQuantity' h8) alt halt pa a g p hok
    exact ⟨hmm, hlt, fun i hi => Option.isSome_iff_exists.mp (hsome i hi)⟩
  · intro low t hpost
    have hTI := takenInv_readPost' hI.1.1.2.2.2.2.2 hcfgX hpost
    have hregs : t.regs = u.regs := by obtain ⟨_, _, _, _, _, _, _, hr, _⟩ := hpost; exact hr
    have hcfgT : Translate.cfgAt t (BitVec.addInt va 8) = some c :=
      hFT.cfgAt_some_of_regs hcfg8 hregs
    obtain ⟨c', hSc'⟩ := inScope_of_sameRegs_takenInv' hB hI hregs hTI (BitVec.addInt va 8) acc
      hSc.el0 hSc.nonsecure
      (by rcases hSc.kind with h | h | h; exact Or.inl h; (rw [hAs] at h; cases h); exact Or.inr h)
      hSc.plain
    have := Option.some.inj (hSc'.cfg.symm.trans hcfgT)
    subst this
    refine ⟨hSc', fun alt halt pa a g p hok => ?_⟩
    have h8' : (BitVec.addInt va 8).toNat % 8 = 0 := by
      rw [show BitVec.addInt va 8 = va + BitVec.ofNat 64 8 from hSP.addInt_natCast va 8,
        BitVec.toNat_add]
      simp only [BitVec.toNat_ofNat]; omega
    obtain ⟨hmm, hlt, hsome⟩ := quantityBacked_of_sameRegs_takenInv' hB hI hregs hTI hcfgT
      (accessOf_fetch' _ hTy) (n := 8) (by simp) (half_inQuantity' h8') alt halt pa a g p hok
    exact ⟨hmm, hlt, fun i hi => Option.isSome_iff_exists.mp (hsome i hi)⟩

private theorem pairCrossReadArgs_of'
    {W : Footprint} {sX u : State} (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX)
    (hI : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Translate.Cfg} (hSc : Translate.InScope u va acc c) (hD : Mem.Store.DataLoadAcc acc)
    (hW : n = 8 ∨ n = 16) (hAl : isAligned va (n / 2) = true) (hCross : ¬ inQuantity16 va n)
    (hNoHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (hNS : NoVaRangeStraddle' va n) : PairCrossReadArgs u va n acc c := by
  have hTy := hD.data
  have hh := readHalf_of' hW
  have hHW : readHalf n = 1 ∨ readHalf n = 2 ∨ readHalf n = 4 ∨ readHalf n = 8 ∨
      readHalf n = 16 := by rw [hh]; omega
  have hHal : isAligned va (readHalf n) = true := by rw [hh]; exact hAl
  have hq1 := hSP.inQuantity16_of_aligned hHW hHal
  have hmod : va.toNat % readHalf n = 0 := by unfold isAligned at hHal; simpa using hHal
  have hcfgH : Translate.cfgAt u (BitVec.addInt va (readHalf n)) = some c := by
    rw [hSP.addInt_natCast]; exact (straddle_cfgs' hI hSc.cfg hNS).1 _ (by rw [hh]; omega)
  have hcfgX : Translate.cfgAt sX va = some c := (hI.1.1.2.2.2.2.1 va).symm.trans hSc.cfg
  unfold PairCrossReadArgs
  refine ⟨hSc, hD, memPremises_of_execInvW' hB hI hM, hW, hAl, hCross, hNoHalves,
    bigEndian_false_of_execInvW' hB hI _ (notNV2' hTy), ?_, ?_⟩
  · intro alt halt pa a g p hok
    obtain ⟨hmm, hlt, hsome⟩ := quantityBacked_of_execInvW' hB hI hSc.cfg (accessOf_fetch' _ hTy)
      hHW hq1 alt halt pa a g p hok
    exact ⟨hmm, hlt, fun i hi => Option.isSome_iff_exists.mp (hsome i hi)⟩
  · intro low t hpost
    have hTI := takenInv_readPost' hI.1.1.2.2.2.2.2 hcfgX hpost
    have hregs : t.regs = u.regs := by obtain ⟨_, _, _, _, _, _, _, hr, _⟩ := hpost; exact hr
    have hcfgT : Translate.cfgAt t (BitVec.addInt va (readHalf n)) = some c :=
      hFT.cfgAt_some_of_regs hcfgH hregs
    obtain ⟨c', hSc'⟩ := inScope_of_sameRegs_takenInv' hB hI hregs hTI
      (BitVec.addInt va (readHalf n)) acc hSc.el0 hSc.nonsecure
      (by
        rcases hSc.kind with h | h | h
        · exact Or.inl h
        · rcases hTy with k | k <;> rw [k] at h <;> cases h
        · exact Or.inr h)
      hSc.plain
    have := Option.some.inj (hSc'.cfg.symm.trans hcfgT)
    subst this
    refine ⟨hSc', fun alt halt pa a g p hok => ?_⟩
    have hq2 : inQuantity16 (BitVec.addInt va (readHalf n)) (readHalf n) := by
      apply hSP.inQuantity16_of_aligned hHW
      unfold isAligned
      rw [hSP.addInt_natCast, BitVec.toNat_add]
      simp only [BitVec.toNat_ofNat, beq_iff_eq]
      rw [hh] at hmod ⊢
      rcases hW with rfl | rfl <;> omega
    obtain ⟨hmm, hlt, hsome⟩ := quantityBacked_of_sameRegs_takenInv' hB hI hregs hTI hcfgT
      (accessOf_fetch' _ hTy) hHW hq2 alt halt pa a g p hok
    exact ⟨hmm, hlt, fun i hi => Option.isSome_iff_exists.mp (hsome i hi)⟩

private theorem pairCrossReadArgs_straddle' {W : Footprint} {sX u : State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Translate.Cfg}
    (hSc : Translate.InScope u va acc c)
    (hF : ∀ (m : Translate.PhysMem) aligned,
      ∀ alt ∈ (Translate.translate c m (Translate.accessOf acc aligned) va).alts,
        ∃ kind level, alt.outcome = .fault kind level)
    (hD : Mem.Store.DataLoadAcc acc) (hW : n = 8 ∨ n = 16) (hAl : isAligned va (n / 2) = true)
    (hCross : ¬ inQuantity16 va n)
    (hNoHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) :
    PairCrossReadArgs u va n acc c := by
  have hTy := hD.data
  have hh := readHalf_of' hW
  have hHW : readHalf n = 1 ∨ readHalf n = 2 ∨ readHalf n = 4 ∨ readHalf n = 8 ∨
      readHalf n = 16 := by rw [hh]; omega
  have hHal : isAligned va (readHalf n) = true := by rw [hh]; exact hAl
  have hq1 := hSP.inQuantity16_of_aligned hHW hHal
  unfold PairCrossReadArgs
  refine ⟨hSc, hD, memPremises_of_execInvW' hB hI hM, hW, hAl, hCross, hNoHalves,
    bigEndian_false_of_execInvW' hB hI _ (notNV2' hTy), ?_,
    fun low t hpost => (readPost_false' hF hpost).elim⟩
  intro alt halt pa a g p hok
  obtain ⟨hmm, hlt, hsome⟩ := quantityBacked_of_execInvW' hB hI hSc.cfg (accessOf_fetch' _ hTy)
    hHW hq1 alt halt pa a g p hok
  exact ⟨hmm, hlt, fun i hi => Option.isSome_iff_exists.mp (hsome i hi)⟩

private theorem memReadPPremise_of_readPQ'
    {W : Footprint} {sX u : State} (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX)
    (hI : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {pair : Bool}
    (hQ : ReadPQ u n acc pair) (hNS : NoVaRangeStraddle' va n)
    (hOff : ¬ OrderedOffHalvesP' va n acc pair) : MemReadPPremise u va n acc pair := by
  obtain ⟨c, hSc⟩ := readPQ_scope' hB hI hQ va
  have hQ' := hQ
  obtain ⟨hW, hPW, hD, -⟩ := hQ'
  have hTy := hD.data
  unfold MemReadPPremise
  by_cases hH : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false
  · by_cases hOrd : (acc.acqsc || acc.acqpc || acc.relsc) = false
    · by_cases hIn : inQuantity16 va n
      · refine Or.inl ⟨c, hSc, hH, hW, hPW, hD, hOrd, hIn, memPremises_of_execInvW' hB hI hM,
          bigEndian_false_of_execInvW' hB hI _ (notNV2' hTy), ?_⟩
        intro alt halt pa a g p hok
        exact quantityBacked_of_execInvW' hB hI hSc.cfg (accessOf_fetch' _ hTy) hW hIn alt halt
          pa a g p hok
      · by_cases hPA : pair = true ∧ isAligned va (n / 2) = true
        · obtain ⟨rfl, hAl⟩ := hPA
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, c,
            pairCrossReadArgs_of' hB hM hI hSc hD (hPW rfl) hAl hIn hH hNS⟩)))
        · obtain ⟨hcfgsU, hcfgsX⟩ := straddle_cfgs' hI hSc.cfg hNS
          have hScs := readQ_scopes' hB hI (readQ_of_readPQ' hQ hD.plain.1) hcfgsU
          have hMis : IsAligned__1 va
              (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false := by
            cases pair
            · simpa only [Bool.false_eq_true, ite_false] using misaligned_of_cross' hW hIn
            · simp only [ite_true]
              have hAl : isAligned va (n / 2) = false := by
                cases h : isAligned va (n / 2)
                · rfl
                · exact absurd ⟨rfl, h⟩ hPA
              rcases hPW rfl with rfl | rfl
              · exact (readAlignment_eq' va (n := 4) (by simp)).trans hAl
              · exact (readAlignment_eq' va (n := 8) (by simp)).trans hAl
          exact Or.inr (Or.inl ⟨c, hSc, hScs, hH, hD, memPremises_of_execInvW' hB hI hM, hOrd,
            width_of_cross' hW hIn, hMis, hIn, crossBacking' hB hI hTy hcfgsX hcfgsU⟩)
    · rw [Bool.not_eq_false] at hOrd
      exact absurd ⟨hOrd, fun ⟨hAs, hn, h8, _⟩ => by
        rw [hAs, hn, h8] at hH; exact absurd hH (by decide)⟩ hOff
  · simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hH
    obtain ⟨⟨hAsB, rfl⟩, hAl8⟩ := hH
    have hAs : acc.acctype = .AccessType_ASIMD := by
      revert hAsB; cases acc.acctype <;> intro h <;> first | rfl | exact absurd h (by decide)
    refine Or.inr (Or.inr (Or.inl ⟨rfl, c,
      simdReadArgs_of' hB hM hI hSc hD hAs hAl8 (fun hOrd => ?_) hNS⟩))
    cases hA : IsAligned__1 va (if pair then 8 else 16)
    · exact absurd ⟨hOrd, fun ⟨_, _, _, h⟩ => by rw [hA] at h; exact absurd h (by decide)⟩ hOff
    · rfl

/-- D903 (9/11): closes `S3V2Top.Leaves.memReadPPremise_of_readPQ_any`. -/
theorem memReadPPremise_of_readPQ_any_pf
 :
    S3V2F.memReadPPremise_of_readPQ_any := by
  intro W sX u hB hM hI va n acc pair hQ
  by_cases hOff : OrderedOffHalvesP' va n acc pair
  · have hQ' := hQ
    obtain ⟨hW, hPW, hD, -⟩ := hQ'
    have hTy := hD.data
    unfold MemReadPPremise
    cases pair
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hW,
        memReadPremise_of_readQ_any_pf hB hM hI (readQ_of_readPQ' hQ hD.plain.1)⟩)))))
    obtain ⟨hOrd, hNot⟩ := hOff
    have hH : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
      cases h : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8)
      · rfl
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨hAsB, hn⟩, h8⟩ := h
        have hAs : acc.acctype = .AccessType_ASIMD := by
          revert hAsB; cases acc.acctype <;> intro h <;> first | rfl | exact absurd h (by decide)
        exact absurd ⟨hAs, hn, h8, by simpa only [ite_true] using h8⟩ hNot
    obtain ⟨c, hSc⟩ := readPQ_scope' hB hI hQ va
    have hMem := memPremises_of_execInvW' hB hI hM
    have hLit := bigEndian_false_of_execInvW' hB hI _ (notNV2' hTy)
    have hMisOf : isAligned va (n / 2) = false →
        IsAligned__1 va (if true then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) =
          false := by
      intro hAl; simp only [ite_true]
      rcases hPW rfl with rfl | rfl
      · exact (readAlignment_eq' va (n := 4) (by simp)).trans hAl
      · exact (readAlignment_eq' va (n := 8) (by simp)).trans hAl
    by_cases hNS : NoVaRangeStraddle' va n
    · by_cases hIn : inQuantity16 va n
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, c, hSc, hH, hD, hOrd,
          hW, hMem, hLit, fun h => absurd hIn h, fun _ alt halt pa a g p hok => ?_,
          fun h => absurd hIn h, fun h => absurd hIn h⟩))))))
        obtain ⟨hmm, hlt, hsome⟩ := quantityBacked_of_execInvW' hB hI hSc.cfg
          (accessOf_fetch' _ hTy) hW hIn alt halt pa a g p hok
        exact ⟨hmm, hlt, fun i hi => Option.isSome_iff_exists.mp (hsome i hi)⟩
      · cases hAl : isAligned va (n / 2)
        · obtain ⟨hcfgsU, hcfgsX⟩ := straddle_cfgs' hI hSc.cfg hNS
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, c, hSc, hH, hD, hOrd,
            hW, hMem, hLit, fun _ => hMisOf hAl, fun h => absurd h hIn,
            fun _ => readQ_scopes' hB hI (readQ_of_readPQ' hQ hD.plain.1) hcfgsU,
            fun _ => crossBacking' hB hI hTy hcfgsX hcfgsU⟩))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, c,
            pairCrossReadArgs_of' hB hM hI hSc hD (hPW rfl) hAl hIn hH hNS⟩)))
    · obtain ⟨hn1, hn16⟩ := width_bounds' hW
      have hIn : ¬ inQuantity16 va n := fun h => hNS (noStraddle_of_inQuantity' h hn1 hn16)
      have hF := faults_of' hI hSc hn16 hNS
      cases hAl : isAligned va (n / 2)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, c, hSc, hF, hH, hD,
          hMem, hOrd, hW, hMisOf hAl, hIn⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, c,
          pairCrossReadArgs_straddle' hB hM hI hSc hF hD (hPW rfl) hAl hIn hH⟩)))
  · by_cases hNS : NoVaRangeStraddle' va n
    · exact memReadPPremise_of_readPQ' hB hM hI hQ hNS hOff
    obtain ⟨c, hSc⟩ := readPQ_scope' hB hI hQ va
    obtain ⟨hW, hPW, hD, -⟩ := hQ
    obtain ⟨hn1, hn16⟩ := width_bounds' hW
    have hIn : ¬ inQuantity16 va n := fun h => hNS (noStraddle_of_inQuantity' h hn1 hn16)
    have hF := faults_of' hI hSc hn16 hNS
    unfold MemReadPPremise
    by_cases hH : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false
    · by_cases hOrd : (acc.acqsc || acc.acqpc || acc.relsc) = false
      · by_cases hPA : pair = true ∧ isAligned va (n / 2) = true
        · obtain ⟨rfl, hAl⟩ := hPA
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, c,
            pairCrossReadArgs_straddle' hB hM hI hSc hF hD (hPW rfl) hAl hIn hH⟩)))
        · have hMis : IsAligned__1 va
              (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false := by
            cases pair
            · simpa only [Bool.false_eq_true, ite_false] using misaligned_of_cross' hW hIn
            · simp only [ite_true]
              have hAl : isAligned va (n / 2) = false := by
                cases h : isAligned va (n / 2)
                · rfl
                · exact absurd ⟨rfl, h⟩ hPA
              rcases hPW rfl with rfl | rfl
              · exact (readAlignment_eq' va (n := 4) (by simp)).trans hAl
              · exact (readAlignment_eq' va (n := 8) (by simp)).trans hAl
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hSc, hF, hH, hD,
            memPremises_of_execInvW' hB hI hM, hOrd, width_of_cross' hW hIn, hMis, hIn⟩))))
      · rw [Bool.not_eq_false] at hOrd
        exact absurd ⟨hOrd, fun ⟨hAs, hn, h8, _⟩ => by
          rw [hAs, hn, h8] at hH; exact absurd hH (by decide)⟩ hOff
    · simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hH
      obtain ⟨⟨hAsB, rfl⟩, hAl8⟩ := hH
      have hAs : acc.acctype = .AccessType_ASIMD := by
        revert hAsB; cases acc.acctype <;> intro h <;> first | rfl | exact absurd h (by decide)
      refine Or.inr (Or.inr (Or.inl ⟨rfl, c,
        simdReadArgs_straddle' hB hM hI hSc hF hD hAs hAl8 (fun hOrd => ?_)⟩))
      cases hA : IsAligned__1 va (if pair then 8 else 16)
      · exact absurd ⟨hOrd, fun ⟨_, _, _, h⟩ => by rw [hA] at h; exact absurd h (by decide)⟩ hOff
      · rfl

end ReadProofs

end IsaWitness.Std.Cycle.Proof.S3V2Surge
