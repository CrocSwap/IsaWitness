/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Memory.Internal.StoreProof
public import IsaWitness.ModelIface.Arch.Memory.Internal.StorePair

/-! # Aligned single store: the write succeeds, keeps the registers and writes the plan's bytes

(card-kit lane L3, Doug D1999; reviewer-3 W2.) `StoreGPRAligned` (`storeGPRAligned_holds`) gives
the plan fold of memory but not the registers; `memSet2_aligned_run`'s `StorePost` gives
`s'.regs = s.regs`. `Mem_set__2` is a function, so both describe the same final state. -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hTranslateInternalL2TopAddr :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
variable [hTranslateInternalL2TopFull :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
variable [hTranslateInternalL2TopFrame :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
variable [hTranslateInternalWpDet :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
variable [hTranslateInternalL2Loop :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
variable [hTranslateInternalL2Pre :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
variable [hTranslateInternalL2AFDB :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
variable [hTranslateInternalL2Igp :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
variable [hTranslateInternalL2S1Top :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
variable [hTranslateInternalL2Tail :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
variable [hFetchFetchTransport :
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
variable [hFetchFetchControl :
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
variable [hFetchFetchWord :
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

/-! # Proofs of the store package (S1 first) -/

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof

/-- **Aligned single store with its registers** (`StoreGPRAligned`'s hypotheses): `Mem_set__2`
succeeds, keeps every register, memory is the plan fold, and the plan's PAs are distinct. -/
theorem storeAligned_regs (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat)
    (hi : Bool) (v : BitVec (n * 8)) (c : Cfg) (plan : List (Nat × Option LeafUpdate))
    (I : InScope s va acc c) (A : StoreAcc acc) (M : MemPremises s)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hal : isAligned va n = true)
    (hq : inQuantity16 va n) (hplan : writePlan s va n = some plan)
    (hmmio : ∀ p ∈ plan, isMMIO p.1 = false) (hwrapP : ∀ p ∈ plan, p.1 + 1 ≤ 2 ^ 56)
    (hdesc : ∀ i < n, ∀ c', cfgAt s (va + BitVec.ofNat 64 i) = some c' →
      ∀ a ∈ (translate c' (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 i)).reads, ∀ j < 8,
        ∀ p ∈ plan, p.1 ≠ a + j)
    (hle : runVal (BigEndian acc.acctype) s = some false)
    (hv : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) :
    ∃ s', Mem_set__2 va n acc false hi v s = .ok () s' ∧ s'.regs = s.regs ∧
      s'.mem = (plan.zipIdx).foldl (fun m (p, i) =>
        let m := applyUpdate c.ee m p.2
        m.insert p.1 ((BitVec.cast (by omega) v : BitVec (8 * n)).extractLsb' (8 * i) 8)) s.mem ∧
      ∀ i < plan.length, ∀ k < plan.length, plan[i]!.1 = plan[k]!.1 → i = k := by
  obtain ⟨s', hok, -, -, -, hmem, -⟩ :=
    storeGPRAligned_holds s va acc n hi v c plan I A M hn hal hq hplan hmmio hwrapP hdesc hle hv
  have hacc : accessOf acc true = { fetch := false, read := false, write := true, aligned := true }
      := by
    unfold accessOf; rw [A.read, A.write]; rcases A.gpr with h | h <;> rw [h] <;> rfl
  have hal' : va.toNat % n = 0 := by unfold isAligned at hal; simpa using hal
  have hn1 : 0 < n := by rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide
  unfold writePlan at hplan
  rw [hal] at hplan
  have hlen : plan.length = n := by rw [mapM_length _ _ _ hplan, List.length_range]
  have hpl : ∀ i < n, writeAt? s (va + BitVec.ofNat 64 i) true = some (plan.getD i (0, none)) := by
    intro i hi
    have := mapM_some_getD _ (List.range n) plan (0, none) hplan i (by simpa using hi)
    simpa using this
  have hp0 := hpl 0 hn1
  rw [show va + BitVec.ofNat 64 0 = va from BitVec.add_zero va] at hp0
  unfold writeAt? at hp0
  simp only [I.cfg, Option.bind_eq_bind, Option.bind_some] at hp0
  cases hq0 : plan.getD 0 (0, none) with
  | mk pa0 u0 =>
  rw [hq0] at hp0
  have ⟨attrs, nG, gp, alternatives⟩ := UserView.okResult_singleton _ pa0 u0 hp0
  have hget : ∀ i < n, plan.getD i (0, none) = (pa0 + i, u0) := by
    intro i hi
    obtain ⟨cfgi, oki⟩ := translateLane hn s va c _ I.cfg hal' pa0 u0 hp0 i hi
    have h := hpl i hi
    unfold writeAt? at h
    simp only [cfgi, Option.bind_eq_bind, Option.bind_some, oki, Option.some.injEq] at h
    exact h.symm
  have hplanEq : plan = (List.range n).map (fun i => (pa0 + i, u0)) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      have e : plan.getD i (0, none) = plan[i] := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
      rw [← e, hget i (by omega)]
      simp
  have hmemP : ∀ i < n, (pa0 + i, u0) ∈ plan := by
    intro i hi; rw [hplanEq]; exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  have hall : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56
          := by
    intro alt halt
    rw [hacc, alternatives, List.mem_singleton] at halt
    subst halt
    refine ⟨pa0, attrs, nG, gp, rfl, fun i hi => hmmio (pa0 + i, u0) (hmemP i hi), ?_⟩
    have := hwrapP (pa0 + (n - 1), u0) (hmemP (n - 1) (by omega))
    simp only at this
    omega
  obtain ⟨u, s'', hrun, post⟩ := memSet2_aligned_run hi v I A M hn hal hq hle hall
  rw [hok] at hrun
  injection hrun with _ hs
  subst hs
  obtain ⟨alt, -, pa, a, g, p, -, hregs, -⟩ := post
  have g : ∀ i < n, plan[i]!.1 = pa0 + i := fun i hi => by
    have h := hget i hi
    simp only [List.getD_eq_getElem?_getD] at h
    simp only [List.getElem!_eq_getElem?_getD]
    exact congrArg Prod.fst h
  refine ⟨s', hok, hregs, hmem, fun i hi k hk e => ?_⟩
  rw [hlen] at hi hk
  have := g i hi
  have := g k hk
  omega

/-- **Pair store within one 16-byte quantity, with its registers** (`storeGPR_pairQ`'s
hypotheses): `Mem_set__2` (pair) succeeds, keeps every register, memory is the plan fold, and the
plan's PAs are distinct. -/
theorem storePairQ_regs (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat) (hi : Bool)
    (v : BitVec (n * 8)) (c : Cfg) (plan : List (Nat × Option LeafUpdate))
    (I : InScope s va acc c) (A : StoreAcc acc) (M : MemPremises s)
    (hn8 : n = 8 ∨ n = 16) (hal2 : isAligned va (n / 2) = true) (hq : inQuantity16 va n)
    (hplan : writePlan s va n = some plan)
    (hmmio : ∀ p ∈ plan, isMMIO p.1 = false) (hwrapP : ∀ p ∈ plan, p.1 + 1 ≤ 2 ^ 56)
    (hdesc : ∀ i < n, ∀ c', cfgAt s (va + BitVec.ofNat 64 i) = some c' →
      ∀ a ∈ (translate c' (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 i)).reads, ∀ j < 8,
        ∀ p ∈ plan, p.1 ≠ a + j)
    (hle : runVal (BigEndian acc.acctype) s = some false)
    (hv : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
        assumption) :
    ∃ s', Mem_set__2 va n acc true hi v s = .ok () s' ∧ s'.regs = s.regs ∧
      s'.mem = (plan.zipIdx).foldl (fun m (p, i) =>
        let m := applyUpdate c.ee m p.2
        m.insert p.1 ((BitVec.cast (by omega) v : BitVec (8 * n)).extractLsb' (8 * i) 8)) s.mem ∧
      ∀ i < plan.length, ∀ k < plan.length, plan[i]!.1 = plan[k]!.1 → i = k := by
  obtain ⟨s', hok, -, -, -, hmem, -⟩ :=
    storeGPR_pairQ s va acc n hi v c plan I A M hn8 hal2 hq hplan hmmio hwrapP hdesc hle hv
  have hacc : accessOf acc true = { fetch := false, read := false, write := true, aligned := true }
      := by
    unfold accessOf; rw [A.read, A.write]; rcases A.gpr with h | h <;> rw [h] <;> rfl
  have hal2' : va.toNat % (n / 2) = 0 := by unfold isAligned at hal2; simpa using hal2
  have hn1 : 0 < n := by omega
  have hQ := inQuantity16_toNat hq (by omega) (by omega)
  unfold writePlan at hplan
  generalize hb : isAligned va n = b at hplan
  have hlen : plan.length = n := by rw [mapM_length _ _ _ hplan, List.length_range]
  have hpl : ∀ i < n, writeAt? s (va + BitVec.ofNat 64 i) b = some (plan.getD i (0, none)) := by
    intro i hi
    have := mapM_some_getD _ (List.range n) plan (0, none) hplan i (by simpa using hi)
    simpa using this
  have hp0 := hpl 0 hn1
  rw [show va + BitVec.ofNat 64 0 = va from BitVec.add_zero va] at hp0
  unfold writeAt? at hp0
  simp only [I.cfg, Option.bind_eq_bind, Option.bind_some] at hp0
  cases hq0 : plan.getD 0 (0, none) with
  | mk pa0 u0 =>
  rw [hq0] at hp0
  have ht : translate c (memOf s) (accessOf acc true) va =
      translate c (memOf s) { fetch := false, read := false, write := true, aligned := b } va := by
    rw [hacc]
    cases b with
    | false => exact translate_aligned_irrel _ _ _ _ _ _ _ true hp0
    | true => rfl
  have ⟨attrs, nG, gp, alternatives⟩ := UserView.okResult_singleton _ pa0 u0 hp0
  have hget : ∀ i < n, plan.getD i (0, none) = (pa0 + i, u0) := by
    intro i hi
    obtain ⟨cfgi, oki⟩ := translateLaneQ s va c _ I.cfg pa0 u0 hp0 i (by omega)
    have h := hpl i hi
    unfold writeAt? at h
    simp only [cfgi, Option.bind_eq_bind, Option.bind_some, oki, Option.some.injEq] at h
    exact h.symm
  have hplanEq : plan = (List.range n).map (fun i => (pa0 + i, u0)) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      have e : plan.getD i (0, none) = plan[i] := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
      rw [← e, hget i (by omega)]
      simp
  have hmemP : ∀ i < n, (pa0 + i, u0) ∈ plan := by
    intro i hi; rw [hplanEq]; exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  have hall : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56
          := by
    intro alt halt
    rw [ht, alternatives, List.mem_singleton] at halt
    subst halt
    refine ⟨pa0, attrs, nG, gp, rfl, fun i hi => hmmio (pa0 + i, u0) (hmemP i hi), ?_⟩
    have := hwrapP (pa0 + (n - 1), u0) (hmemP (n - 1) (by omega))
    simp only at this
    omega
  obtain ⟨u, s'', hrun, post⟩ := memSet2_pairQ_run hi v I A M hn8 hal2' hq hle hall
  rw [hok] at hrun
  injection hrun with _ hs
  subst hs
  obtain ⟨alt, -, pa, a, g, p, -, hregs, -⟩ := post
  have g0 : ∀ i < n, plan[i]!.1 = pa0 + i := fun i hi => by
    have h := hget i hi
    simp only [List.getD_eq_getElem?_getD] at h
    simp only [List.getElem!_eq_getElem?_getD]
    exact congrArg Prod.fst h
  refine ⟨s', hok, hregs, hmem, fun i hi k hk e => ?_⟩
  rw [hlen] at hi hk
  have := g0 i hi
  have := g0 k hk
  omega

end IsaWitness.Std.Mem.Store
