/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.Cycle.Proof.S3V2.TakenInv
public import IsaWitness.Cycle.Proof.S3V2.MemArgs
public import IsaWitness.Cycle.Proof.S3V2.MemState
public import IsaWitness.ModelIface.Arch.Interface.S3Straddle
public import IsaWitness.ModelIface.Step.Interface.S3Straddle
public import IsaWitness.ModelIface.Step.Interface.S3MemHelpers
public import IsaWitness.ModelIface.Step.Interface.S3WriteP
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

section WritePProofs
variable
  [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
  [hSPr : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
  [hSU : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
  [hSec : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [hMH : IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [hSS : IsaWitness.ModelIface.Step.S3Straddle.Facts]
  [hWP : IsaWitness.ModelIface.Step.S3WriteP.Facts]

private theorem wNotNV2' {acc : AccessDescriptor}
    (hTy : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) :
    (acc.acctype == AccessType.AccessType_NV2) = false := by
  rcases hTy with h | h <;> rw [h] <;> rfl

private theorem wAccessOf_fetch' {acc : AccessDescriptor} (b : Bool)
    (hTy : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) :
    (Translate.accessOf acc b).fetch = false := by
  unfold Translate.accessOf; rcases hTy with h | h <;> rw [h] <;> rfl

private theorem memOf_eq_of_get?_eq_wp {s1 s2 : State} {a : Nat}
    (h : s1.mem.get? a = s2.mem.get? a) : Translate.memOf s1 a = Translate.memOf s2 a := by
  unfold Translate.memOf
  rw [Std.ExtHashMap.getD_eq_getD_getElem?, Std.ExtHashMap.getD_eq_getD_getElem?,
    ← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, h]

private theorem storeBytes_isSome' {n : Nat} (m : Std.ExtHashMap Nat (BitVec 8)) (pa : Nat)
    (v : BitVec (8 * n)) (a : Nat) (h : (m.get? a).isSome) :
    ((Mem.Store.storeBytes m pa v).get? a).isSome := by
  have hfold : ∀ (ps : List (Nat × BitVec 8)) (m0 : Std.ExtHashMap Nat (BitVec 8)),
      (m0.get? a).isSome →
        ((ps.foldl (fun acc p => acc.insert p.1 p.2) m0).get? a).isSome := by
    intro ps
    induction ps with
    | nil => intro m0 hm0; exact hm0
    | cons p ps ih =>
      intro m0 hm0
      refine ih _ ?_
      rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
      split
      · rfl
      · rwa [← Std.ExtHashMap.get?_eq_getElem?]
  exact hfold _ m h

theorem takenInv_page' {s e e' : State} (hB : DataMemoryBacked s) (hI : TakenInv s e)
    {va : BitVec 64} {c : Translate.Cfg} {acc : Translate.Access}
    (hcfg : Translate.cfgAt s va = some c) (hf : acc.fetch = false) (hw : acc.write = true)
    {alt : Translate.Alt} (halt : alt ∈ (Translate.translate c (Translate.memOf s) acc va).alts)
    {pa : Nat} {attrs : Translate.Attrs} {nG gp : Bool}
    (hok : alt.outcome = .ok pa attrs nG gp)
    (htags : e'.tags = e.tags)
    (hmem : ∀ a, e'.mem.get? a ≠ e.mem.get? a → a / 4096 = pa / 4096)
    (hdom' : ∀ a, (e.mem.get? a).isSome → (e'.mem.get? a).isSome) : TakenInv s e' := by
  obtain ⟨htag, hloc, hflag, hdom⟩ := hI
  refine ⟨htags.trans htag, fun a ha => ?_, fun va' c' acc' hc' d hd => ?_,
    fun a ha => hdom' a (hdom a ha)⟩
  · by_cases he : e'.mem.get? a = e.mem.get? a
    · exact hloc a (he ▸ ha)
    · exact .inl ⟨va, c, acc, hcfg, hw, alt, halt, pa, attrs, nG, gp, hok, hmem a he⟩
  · have hprot := hB.tablesProtected va c hcfg acc hf hw alt halt pa attrs nG gp hok
      va' c' hc' acc' d hd
    unfold pageBase at hprot
    have hsame : Translate.readDesc (Translate.memOf e') c'.ee d =
        Translate.readDesc (Translate.memOf e) c'.ee d := by
      apply hAS.readDesc_congr
      intro i hi
      apply memOf_eq_of_get?_eq_wp
      apply Classical.byContradiction
      intro hne
      have := hmem (d + i) hne
      omega
    rw [hsame]; exact hflag va' c' acc' hc' d hd

theorem takenInv_store' {s e e' : State} (hB : DataMemoryBacked s) (hI : TakenInv s e)
    {va : BitVec 64} {c : Translate.Cfg} {acc : Translate.Access}
    (hcfg : Translate.cfgAt s va = some c) (hf : acc.fetch = false) (hw : acc.write = true)
    {alt : Translate.Alt} (halt : alt ∈ (Translate.translate c (Translate.memOf s) acc va).alts)
    {pa : Nat} {attrs : Translate.Attrs} {nG gp : Bool}
    (hok : alt.outcome = .ok pa attrs nG gp)
    {n : Nat} (v : BitVec (8 * n)) (hpage : ∀ i < n, (pa + i) / 4096 = pa / 4096)
    (htags : e'.tags = e.tags) (hmem : e'.mem = Mem.Store.storeBytes e.mem pa v) :
    TakenInv s e' := by
  refine takenInv_page' hB hI hcfg hf hw halt hok htags (fun a ha => ?_) (fun a ha => ?_)
  · apply Classical.byContradiction
    intro hp; apply ha
    rw [hmem, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.get?_eq_getElem?]
    exact hSP.storeBytes_getElem?_out e.mem pa v a fun i hi he => hp (he ▸ hpage i hi)
  · rw [hmem]; exact storeBytes_isSome' e.mem pa v a ha

theorem takenInv_storePost' {sX e e' : State} (hB : DataMemoryBacked sX) (hI : TakenInv sX e)
    {va : BitVec 64} {c : Translate.Cfg} {acc : Translate.Access}
    (hcfg : Translate.cfgAt sX va = some c) (hf : acc.fetch = false) (hw : acc.write = true)
    {n : Nat} {v : BitVec (8 * n)}
    (hpage : ∀ alt ∈ (Translate.translate c (Translate.memOf e) acc va).alts,
      ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp →
        ∀ i < n, (pa + i) / 4096 = pa / 4096)
    (hpost : Mem.Store.StorePost e (Translate.translate c (Translate.memOf e) acc va) c.ee n v e')
    (htags : e'.tags = e.tags) : TakenInv sX e' := by
  obtain ⟨alt, halt, pa, attrs, nG, gp, hok, -, hmem, -⟩ := hpost
  let mid : State := { e with mem := Translate.applyUpdate c.ee e.mem alt.update }
  have hmid : TakenInv sX mid := by
    cases hu : alt.update with
    | none => exact takenInv_congr' (e := e) (by simp [mid, hu, Translate.applyUpdate]) rfl hI
    | some upd => exact takenInv_update_at' hI hcfg halt hu rfl (by simp [mid, hu])
  obtain ⟨alt0, h0, ho0⟩ := (takenInv_translate' hI hcfg acc).2 alt halt pa attrs nG gp hok
  exact takenInv_store' hB hmid hcfg hf hw h0 ho0 v (hpage alt halt pa attrs nG gp hok) htags hmem

theorem takenInv_storeWalked' {W : Footprint} {sX u : State}
    (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u)
    {c : Translate.Cfg} {acc : AccessDescriptor} {va : BitVec 64} {n : Nat}
    (hTy : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (hWr : acc.write = true)
    (hcfgs : ∀ j < n, Translate.cfgAt sX (va + BitVec.ofNat 64 j) = some c)
    {m : Std.ExtHashMap Nat (BitVec 8)}
    (hw : Translate.Proof.StoreWalked c acc va n u.mem m) :
    TakenInv sX { u with mem := m } := by
  unfold Translate.Proof.StoreWalked at hw
  apply hw (fun m => TakenInv sX { u with mem := m })
  · exact hI.1.1.2.2.2.2.2
  · intro x y hx hstep
    unfold Translate.Proof.StoreStep at hstep
    obtain ⟨al, j, hj, alt, hmem, pa, attrs, ng, gp, hok, byte, rfl⟩ := hstep
    have he1 : TakenInv sX { u with mem := Translate.applyUpdate c.ee x alt.update } := by
      cases hu : alt.update with
      | none => simpa [Translate.applyUpdate, hu] using hx
      | some up =>
        exact takenInv_update_at' hx (hcfgs j hj)
          (e' := { u with mem := Translate.applyUpdate c.ee x (some up) }) hmem hu rfl rfl
    obtain ⟨alt0, h0, ho0⟩ := (takenInv_translate' hx (hcfgs j hj) _).2 alt hmem pa attrs ng gp hok
    exact takenInv_store' hB he1 (hcfgs j hj) (wAccessOf_fetch' al hTy) hWr h0 ho0 byte
      (fun i hi => by
        have hi0 : i = 0 := by omega
        simp [hi0]) rfl rfl

theorem storeCrossBacking' {W : Footprint} {sX u : State}
    (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u) {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Translate.Cfg}
    (hTy : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (hWr : acc.write = true)
    (hcfgsX : ∀ j < n, Translate.cfgAt sX (va + BitVec.ofNat 64 j) = some c)
    (hcfgsU : ∀ j < n, Translate.cfgAt u (va + BitVec.ofNat 64 j) = some c) :
    ∀ i < n, ∀ aligned (t : State), t.regs = u.regs →
      Translate.Proof.CrossingReadMemory u c acc va n t.mem →
      Translate.Proof.StoreWalked c acc va n u.mem t.mem →
      ∀ alt ∈ (Translate.translate c (Translate.memOf t) (Translate.accessOf acc aligned)
        (va + BitVec.ofNat 64 i)).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          Translate.isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56 ∧
          ∀ j < n, ∀ a ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc true)
            (va + BitVec.ofNat 64 j)).reads, ∀ k < 8, pa ≠ a + k := by
  intro i hi aligned t _ _ hwalk alt halt pa attrs ng gp hok
  have hTI := takenInv_storeWalked' hB hI hTy hWr hcfgsX hwalk
  have hcfgT : Translate.cfgAt { u with mem := t.mem } (va + BitVec.ofNat 64 i) = some c :=
    hFT.cfgAt_some_of_regs (hcfgsU i hi) rfl
  obtain ⟨hmm, hlt, -⟩ := takenInv_pageBacked' hB hTI hcfgT (hcfgT.trans (hcfgsX i hi).symm)
    (wAccessOf_fetch' aligned hTy) halt hok (n := 1) (by omega)
  refine ⟨by simpa using hmm 0 (by omega), hlt, ?_⟩
  intro j hj a ha k hk heq
  obtain ⟨alt0, h0, ho0⟩ := (takenInv_translate' hTI (hcfgsX i hi) _).2 alt halt pa attrs ng gp hok
  have hreads := (takenInv_translate' hI.1.1.2.2.2.2.2 (hcfgsX j hj)
    (Translate.accessOf acc true)).1
  have ha' : a ∈ (Translate.translate c (Translate.memOf sX) (Translate.accessOf acc true)
      (va + BitVec.ofNat 64 j)).reads := by rw [← hreads]; exact ha
  obtain ⟨h7, h0'⟩ := hB.tablesProtected _ c (hcfgsX i hi) _ (wAccessOf_fetch' aligned hTy) hWr
    alt0 h0 pa attrs ng gp ho0 _ c (hcfgsX j hj) _ a ha'
  unfold pageBase at h7 h0'; omega

private theorem writePQ_scope' {W : Footprint} {sX u : State}
    (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u) {n : Nat} {acc : AccessDescriptor}
    {pair : Bool} (hQ : WritePQ n acc pair) (va : BitVec 64) :
    ∃ c : Translate.Cfg, Translate.InScope u va acc c := by
  obtain ⟨_, hEl, hSs, hTy, hTx, hNf, hFf, hLs, hTa, hA32, -⟩ := hQ
  exact inScope_of_execInvW' hB hI va acc hEl hSs hTy ⟨hTx, hNf, hFf, hLs, hTa, hA32⟩

private theorem writePQ_pair' {n : Nat} {acc : AccessDescriptor} (hQ : WritePQ n acc true) :
    acc.acctype = .AccessType_GPR ∧ Mem.Store.StoreAcc acc ∧ (n = 8 ∨ n = 16) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hWr, hRd, hAt, hRcw, -, hW8, hGE, hOrd, -⟩ := hQ
  obtain ⟨hG, hEx⟩ := hGE rfl
  obtain ⟨hAq, hAp, hRl⟩ := hOrd hEx
  exact ⟨hG, ⟨Or.inl hG, hWr, hRd, ⟨hEx, hAt, hAq, hAp, hRl, hRcw⟩⟩, hW8 rfl⟩

private theorem writePQ_scopes' {W : Footprint} {sX u : State}
    (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u) {n : Nat} {acc : AccessDescriptor}
    {pair : Bool} (hQ : WritePQ n acc pair) {va : BitVec 64} {c : Translate.Cfg}
    (hcfgs : ∀ j < n, Translate.cfgAt u (va + BitVec.ofNat 64 j) = some c) :
    ∀ i < n, Translate.InScope u (va + BitVec.ofNat 64 i) acc c := by
  intro i hi
  obtain ⟨c', hSc'⟩ := writePQ_scope' hB hI hQ (va + BitVec.ofNat 64 i)
  have := Option.some.inj (hSc'.cfg.symm.trans (hcfgs i hi))
  subst this; exact hSc'

private theorem memWritePPremise_pairInQuantity' {W : Footprint} {sX u : State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} (v : BitVec (n * 8))
    (hQ : WritePQ n acc true) (hIn : inQuantity16 va n) : MemWritePPremise u va n acc true v := by
  obtain ⟨c, hSc⟩ := writePQ_scope' hB hI hQ va
  obtain ⟨hG, hSt, hW8⟩ := writePQ_pair' hQ
  have hMu := memPremises_of_execInvW' hB hI hM
  have hL := bigEndian_false_of_execInvW' hB hI _ (wNotNV2' (Or.inl hG))
  have hWd : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by omega
  have hRam : ∀ alt ∈ (Translate.translate c (Translate.memOf u)
      (Translate.accessOf acc (Mem.Store.isAligned va (n / 2))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 := by
    intro alt halt pa attrs ng gp hok
    obtain ⟨h1, h2, -⟩ := quantityBacked_of_execInvW' hB hI hSc.cfg
      (wAccessOf_fetch' _ (Or.inl hG)) hWd hIn alt halt pa attrs ng gp hok
    exact ⟨h1, h2⟩
  have hNotT16 : u.regs.«__ThisInstrEnc» ≠ .__T16 := by
    rw [hI.1.1.2.1.2]; intro h; cases h
  unfold MemWritePPremise
  exact Or.inr (Or.inl ⟨rfl, c, hSc, hSt, hG, hMu, hW8, hIn, hL, hRam,
    hWP.memSet1Pair_tags hI.1.1.1 hI.1.1.2.1.1.1 hI.1.1.2.1.1.2.1 hI.1.1.2.1.1.2.2 hNotT16
      hSc hSt hG hMu hW8 hIn hL v hRam⟩)

private theorem writePairCross_body' {W : Footprint} {sX u : State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} (hQ : WritePQ n acc true)
    (hAl : Mem.Store.isAligned va (n / 2) = true) (hCross : ¬ Mem.Store.inQuantity16 va n)
    (hNS : NoVaRangeStraddle' va n) :
    ∃ c : Translate.Cfg,
      Translate.InScope u va acc c ∧ Mem.Store.StoreAcc acc ∧ acc.acctype = .AccessType_GPR ∧
      Mem.Store.MemPremises u ∧ (n = 8 ∨ n = 16) ∧ Mem.Store.isAligned va (n / 2) = true ∧
      ¬ Mem.Store.inQuantity16 va n ∧ Translate.runVal (BigEndian acc.acctype) u = some false ∧
      (∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc true) va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ i < Mem.Store.readHalf n, Translate.isMMIO (pa + i) = false) ∧
            pa + Mem.Store.readHalf n ≤ 2 ^ 56) ∧
      (∀ low t,
        Mem.Store.StorePost u (Translate.translate c (Translate.memOf u)
          (Translate.accessOf acc true) va) c.ee (Mem.Store.readHalf n) low t →
        Translate.InScope t (BitVec.addInt va (Mem.Store.readHalf n)) acc c ∧
          ∀ alt ∈ (Translate.translate c (Translate.memOf t) (Translate.accessOf acc true)
            (BitVec.addInt va (Mem.Store.readHalf n))).alts,
            ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
              (∀ i < Mem.Store.readHalf n, Translate.isMMIO (pa + i) = false) ∧
                pa + Mem.Store.readHalf n ≤ 2 ^ 56) := by
  obtain ⟨c, hSc⟩ := writePQ_scope' hB hI hQ va
  obtain ⟨hG, hSt, hW⟩ := writePQ_pair' hQ
  have hQ' := hQ
  obtain ⟨-, hEl, hSs, hTy, hTx, hNf, hFf, hLs, hTa, hA32, -⟩ := hQ'
  have hh := readHalf_of' hW
  have hHW : readHalf n = 1 ∨ readHalf n = 2 ∨ readHalf n = 4 ∨ readHalf n = 8 ∨
      readHalf n = 16 := by rw [hh]; omega
  have hHal : isAligned va (readHalf n) = true := by rw [hh]; exact hAl
  have hq1 := hSP.inQuantity16_of_aligned hHW hHal
  have hmod : va.toNat % readHalf n = 0 := by unfold isAligned at hHal; simpa using hHal
  have hcfgH : Translate.cfgAt u (BitVec.addInt va (readHalf n)) = some c := by
    rw [hSP.addInt_natCast]; exact (straddle_cfgs' hI hSc.cfg hNS).1 _ (by rw [hh]; omega)
  have hcfgX : Translate.cfgAt sX va = some c := (hI.1.1.2.2.2.2.1 va).symm.trans hSc.cfg
  refine ⟨c, hSc, hSt, hG, memPremises_of_execInvW' hB hI hM, hW, hAl, hCross,
    bigEndian_false_of_execInvW' hB hI _ (wNotNV2' (Or.inl hG)), ?_, ?_⟩
  · intro alt halt pa a g p hok
    obtain ⟨hmm, hlt, -⟩ := quantityBacked_of_execInvW' hB hI hSc.cfg
      (wAccessOf_fetch' _ (Or.inl hG)) hHW hq1 alt halt pa a g p hok
    exact ⟨hmm, hlt⟩
  · intro low t hpost
    have htags : t.tags = u.tags := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, ht⟩ := hpost; exact ht
    have hregs : t.regs = u.regs := by obtain ⟨_, _, _, _, _, _, _, hr, _⟩ := hpost; exact hr
    have hTI := takenInv_storePost' hB hI.1.1.2.2.2.2.2 hcfgX
      (wAccessOf_fetch' _ (Or.inl hG)) hSt.write
      (fun alt halt pa a g p hok => page_of_quantity' hHW hq1 halt hok) hpost htags
    have hcfgT : Translate.cfgAt t (BitVec.addInt va (readHalf n)) = some c :=
      hFT.cfgAt_some_of_regs hcfgH hregs
    obtain ⟨c', hSc'⟩ := inScope_of_sameRegs_takenInv' hB hI hregs hTI
      (BitVec.addInt va (readHalf n)) acc hEl hSs hTy ⟨hTx, hNf, hFf, hLs, hTa, hA32⟩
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
    obtain ⟨hmm, hlt, -⟩ := quantityBacked_of_sameRegs_takenInv' hB hI hregs hTI hcfgT
      (wAccessOf_fetch' _ (Or.inl hG)) hHW hq2 alt halt pa a g p hok
    exact ⟨hmm, hlt⟩

private theorem writePByteCross_body' {W : Footprint} {sX u : State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} (hQ : WritePQ n acc true)
    (hAl : Mem.Store.isAligned va (n / 2) = false) (hCross : ¬ Mem.Store.inQuantity16 va n)
    (hNS : NoVaRangeStraddle' va n) :
    ∃ c : Translate.Cfg,
      Translate.InScope u va acc c ∧
      (∀ i < n, Translate.InScope u (va + BitVec.ofNat 64 i) acc c) ∧
      Mem.Store.StoreAcc acc ∧ Mem.Store.MemPremises u ∧
      (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
      (n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
      IsAligned__1 va (if true then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false ∧
      ¬ Mem.Store.inQuantity16 va n ∧ Translate.runVal (BigEndian acc.acctype) u = some false ∧
      (∀ i < n, ∀ aligned (t : State), t.regs = u.regs →
        Translate.Proof.CrossingReadMemory u c acc va n t.mem →
        Translate.Proof.StoreWalked c acc va n u.mem t.mem →
        ∀ alt ∈ (Translate.translate c (Translate.memOf t) (Translate.accessOf acc aligned)
          (va + BitVec.ofNat 64 i)).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            Translate.isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56 ∧
            ∀ j < n, ∀ a ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc true)
              (va + BitVec.ofNat 64 j)).reads, ∀ k < 8, pa ≠ a + k) := by
  obtain ⟨c, hSc⟩ := writePQ_scope' hB hI hQ va
  obtain ⟨hcfgsU, hcfgsX⟩ := straddle_cfgs' hI hSc.cfg hNS
  have hScs := writePQ_scopes' hB hI hQ hcfgsU
  obtain ⟨hG, hSt, hW8⟩ := writePQ_pair' hQ
  have hNoHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
    rw [hG]; rfl
  have hMis : IsAligned__1 va
      (if true then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false := by
    rcases hW8 with rfl | rfl
    · exact hSU.isAligned1_false va 4 (by decide) hAl
    · exact hSU.isAligned1_false va 8 (by decide) hAl
  exact ⟨c, hSc, hScs, hSt, memPremises_of_execInvW' hB hI hM, hNoHalves, by omega, hMis, hCross,
    bigEndian_false_of_execInvW' hB hI _ (wNotNV2' (Or.inl hG)),
    storeCrossBacking' hB hI (Or.inl hG) hSt.write hcfgsX hcfgsU⟩

private theorem memWritePPremise_of_writePQ' {W : Footprint} {sX u : State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {pair : Bool} (v : BitVec (n * 8))
    (hQ : WritePQ n acc pair) (hNS : NoVaRangeStraddle' va n) :
    MemWritePPremise u va n acc pair v := by
  have hp : pair = true := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := hQ; exact h
  subst hp
  by_cases hIn : inQuantity16 va n
  · exact memWritePPremise_pairInQuantity' hB hM hI v hQ hIn
  · cases hAl : Mem.Store.isAligned va (n / 2)
    · unfold MemWritePPremise
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,
        writePByteCross_body' hB hM hI hQ hAl hIn hNS⟩))))
    · unfold MemWritePPremise
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,
        writePairCross_body' hB hM hI hQ hAl hIn hNS⟩)))

private theorem writePairCross_straddle' {W : Footprint} {sX u : State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Translate.Cfg}
    (hSc : Translate.InScope u va acc c)
    (hF : ∀ (m : Translate.PhysMem) aligned,
      ∀ alt ∈ (Translate.translate c m (Translate.accessOf acc aligned) va).alts,
        ∃ kind level, alt.outcome = .fault kind level)
    (hQ : WritePQ n acc true) (hAl : Mem.Store.isAligned va (n / 2) = true)
    (hCross : ¬ Mem.Store.inQuantity16 va n) :
    ∃ c : Translate.Cfg,
      Translate.InScope u va acc c ∧ Mem.Store.StoreAcc acc ∧ acc.acctype = .AccessType_GPR ∧
      Mem.Store.MemPremises u ∧ (n = 8 ∨ n = 16) ∧ Mem.Store.isAligned va (n / 2) = true ∧
      ¬ Mem.Store.inQuantity16 va n ∧ Translate.runVal (BigEndian acc.acctype) u = some false ∧
      (∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc true) va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ i < Mem.Store.readHalf n, Translate.isMMIO (pa + i) = false) ∧
            pa + Mem.Store.readHalf n ≤ 2 ^ 56) ∧
      (∀ low t,
        Mem.Store.StorePost u (Translate.translate c (Translate.memOf u)
          (Translate.accessOf acc true) va) c.ee (Mem.Store.readHalf n) low t →
        Translate.InScope t (BitVec.addInt va (Mem.Store.readHalf n)) acc c ∧
          ∀ alt ∈ (Translate.translate c (Translate.memOf t) (Translate.accessOf acc true)
            (BitVec.addInt va (Mem.Store.readHalf n))).alts,
            ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
              (∀ i < Mem.Store.readHalf n, Translate.isMMIO (pa + i) = false) ∧
                pa + Mem.Store.readHalf n ≤ 2 ^ 56) := by
  obtain ⟨hG, hSt, hW⟩ := writePQ_pair' hQ
  have hh := readHalf_of' hW
  have hHW : readHalf n = 1 ∨ readHalf n = 2 ∨ readHalf n = 4 ∨ readHalf n = 8 ∨
      readHalf n = 16 := by rw [hh]; omega
  have hHal : isAligned va (readHalf n) = true := by rw [hh]; exact hAl
  have hq1 := hSP.inQuantity16_of_aligned hHW hHal
  refine ⟨c, hSc, hSt, hG, memPremises_of_execInvW' hB hI hM, hW, hAl, hCross,
    bigEndian_false_of_execInvW' hB hI _ (wNotNV2' (Or.inl hG)), ?_,
    fun low t hpost => (storePost_false' hF hpost).elim⟩
  intro alt halt pa a g p hok
  obtain ⟨hmm, hlt, -⟩ := quantityBacked_of_execInvW' hB hI hSc.cfg
    (wAccessOf_fetch' _ (Or.inl hG)) hHW hq1 alt halt pa a g p hok
  exact ⟨hmm, hlt⟩

/-- D903 (10/11): closes `S3V2Top.Leaves.memWritePPremise_of_writePQ_any`. -/
theorem memWritePPremise_of_writePQ_any_pf : S3V2F.memWritePPremise_of_writePQ_any := by
  intro W _ sX u _ hB hM hI va n acc pair v hQ
  by_cases hNS : NoVaRangeStraddle' va n
  · exact memWritePPremise_of_writePQ' hB hM hI v hQ hNS
  have hp : pair = true := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := hQ; exact h
  subst hp
  obtain ⟨c, hSc⟩ := writePQ_scope' hB hI hQ va
  obtain ⟨hG, hSt, hW8⟩ := writePQ_pair' hQ
  have hn16 : n ≤ 16 := by rcases hW8 with rfl | rfl <;> omega
  have hn1 : 1 ≤ n := by rcases hW8 with rfl | rfl <;> omega
  have hIn : ¬ inQuantity16 va n := fun h => hNS (noStraddle_of_inQuantity' h hn1 hn16)
  have hF := faults_of' hI hSc hn16 hNS
  cases hAl : Mem.Store.isAligned va (n / 2)
  · unfold MemWritePPremise
    have hNoHalves :
        (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
      rw [hG]; rfl
    have hMis : IsAligned__1 va
        (if true then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false := by
      rcases hW8 with rfl | rfl
      · exact hSU.isAligned1_false va 4 (by decide) hAl
      · exact hSU.isAligned1_false va 8 (by decide) hAl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, c, hSc, hF, hSt,
      memPremises_of_execInvW' hB hI hM, hNoHalves, by omega, hMis, hIn,
      bigEndian_false_of_execInvW' hB hI _ (wNotNV2' (Or.inl hG))⟩))))
  · unfold MemWritePPremise
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,
      writePairCross_straddle' hB hM hI hSc hF hQ hAl hIn⟩)))

end WritePProofs

end IsaWitness.Std.Cycle.Proof.S3V2Surge
