/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Memory.Internal.StoreProof
public import IsaWitness.ModelIface.Arch.Memory.Internal.StorePair

/-! # Register frame for a pair crossing a 16-byte boundary

Use memSet2_pairX_run for the two half stores. As in storeGPR_pairX, the second
walk sees the first leaf update but none of the first store's data. Each half's StorePost
keeps all registers. This supplements the existing plan fold without changing StorePair. -/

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

theorem storePairX_regs (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat)
    (v : BitVec (n * 8)) (c : Cfg) (plan : List (Nat × Option LeafUpdate))
    (I : InScope s va acc c) (A : StoreAcc acc) (M : MemPremises s)
    (hn8 : n = 8 ∨ n = 16) (hal2 : isAligned va (n / 2) = true) (hnq : ¬ inQuantity16 va n)
    (hsame : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (hplan : writePlan s va n = some plan)
    (hmmio : ∀ p ∈ plan, isMMIO p.1 = false) (hwrapP : ∀ p ∈ plan, p.1 + 1 ≤ 2 ^ 56)
    (hdesc : ∀ i < n, ∀ c', cfgAt s (va + BitVec.ofNat 64 i) = some c' →
      ∀ a ∈ (translate c' (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 i)).reads, ∀ j < 8,
        ∀ p ∈ plan, p.1 ≠ a + j)
    (hle : runVal (BigEndian acc.acctype) s = some false)
    (hv : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
        assumption) :
    ∃ s', Mem_set__2 va n acc true false v s = .ok () s' ∧
      s'.regs = s.regs := by
  have hacc : accessOf acc true = { fetch := false, read := false, write := true, aligned := true }
      := by
    unfold accessOf; rw [A.read, A.write]; rcases A.gpr with h | h <;> rw [h] <;> rfl
  have hKn : (Int.toNatChecked ((n : Int).ediv 2)) = n / 2 := by
    simp (disch := omega) only [Int.toNatChecked_of_nonneg, ediv2]; omega
  have hal2' : va.toNat % (Int.toNatChecked ((n : Int).ediv 2)) = 0 := by
      rw [hKn]; unfold isAligned at hal2; simpa using hal2
  have hn1 : 0 < n := by omega
  have hKlt : (Int.toNatChecked ((n : Int).ediv 2)) < n := by rw [hKn]; omega
  have hK1 : 1 ≤ (Int.toNatChecked ((n : Int).ediv 2)) := by rw [hKn]; omega
  have hnK : (Int.toNatChecked ((n : Int).ediv 2)) = 1 ∨ (Int.toNatChecked ((n : Int).ediv 2)) = 2 ∨
      (Int.toNatChecked ((n : Int).ediv 2)) = 4 ∨ (Int.toNatChecked ((n : Int).ediv 2)) = 8 ∨
      (Int.toNatChecked ((n : Int).ediv 2)) = 16 := by rw [hKn]; omega
  have hnKK : n = (Int.toNatChecked ((n : Int).ediv 2)) + (Int.toNatChecked ((n : Int).ediv 2)) :=
      by rw [hKn]; omega
  have h0 : va + BitVec.ofNat 64 0 = va := BitVec.add_zero va
  unfold writePlan at hplan
  generalize hb : isAligned va n = b at hplan
  have hlen : plan.length = n := by rw [mapM_length _ _ _ hplan, List.length_range]
  have hpl : ∀ i < n, writeAt? s (va + BitVec.ofNat 64 i) b = some (plan.getD i (0, none)) := by
    intro i hi
    have := mapM_some_getD _ (List.range n) plan (0, none) hplan i (by simpa using hi)
    simpa using this
  have bridge : ∀ x pa u,
      okResult (translate c (memOf s) { fetch := false, read := false, write := true, aligned := b }
          x) =
        some (pa, u) → okResult (translate c (memOf s) (accessOf acc true) x) = some (pa, u) := by
    intro x pa u h
    rw [hacc]
    cases b with
    | false => rw [translate_aligned_irrel _ _ _ _ _ _ _ true h]; exact h
    | true => exact h
  -- byte 0
  have hp0 := hpl 0 hn1
  rw [h0] at hp0
  unfold writeAt? at hp0
  simp only [I.cfg, Option.bind_eq_bind, Option.bind_some] at hp0
  cases hq0 : plan.getD 0 (0, none) with
  | mk pa0 u0 =>
  rw [hq0] at hp0
  -- byte K
  have I2 := hsame (Int.toNatChecked ((n : Int).ediv 2)) hKlt
  have hpK := hpl (Int.toNatChecked ((n : Int).ediv 2)) hKlt
  unfold writeAt? at hpK
  simp only [I2.cfg, Option.bind_eq_bind, Option.bind_some] at hpK
  cases hqK : plan.getD (Int.toNatChecked ((n : Int).ediv 2)) (0, none) with
  | mk pa1 u1 =>
  rw [hqK] at hpK
  have hp0' := bridge va pa0 u0 hp0
  have hpK' := bridge (va + BitVec.ofNat 64 (Int.toNatChecked ((n : Int).ediv 2))) pa1 u1 hpK
  have ⟨attrs0, nG0, gp0, alts0⟩ := UserView.okResult_singleton _ pa0 u0 hp0'
  -- the plan
  have hva2 : (va + BitVec.ofNat 64 (Int.toNatChecked ((n : Int).ediv 2))).toNat % (Int.toNatChecked
      ((n : Int).ediv 2)) = 0 := by
    show (va + BitVec.ofNat 64 (Int.toNatChecked ((n : Int).ediv 2))).toNat % (Int.toNatChecked ((n
        : Int).ediv 2)) = 0
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := va.isLt
    rw [hKn] at hal2' ⊢
    rcases hn8 with rfl | rfl <;> omega
  have hget0 : ∀ i < (Int.toNatChecked ((n : Int).ediv 2)), plan.getD i (0, none) = (pa0 + i, u0) :=
      by
    intro i hi
    obtain ⟨cfgi, oki⟩ := translateLane hnK s va c _ I.cfg hal2' pa0 u0 hp0 i hi
    have h := hpl i (by omega)
    unfold writeAt? at h
    simp only [cfgi, Option.bind_eq_bind, Option.bind_some, oki, Option.some.injEq] at h
    exact h.symm
  have hget1 : ∀ j < (Int.toNatChecked ((n : Int).ediv 2)), plan.getD ((Int.toNatChecked ((n :
      Int).ediv 2)) + j) (0, none) = (pa1 + j, u1) := by
    intro j hj
    obtain ⟨cfgi, oki⟩ := translateLane hnK s (va + BitVec.ofNat 64 (Int.toNatChecked ((n :
        Int).ediv 2))) c _ I2.cfg hva2 pa1 u1 hpK j hj
    have h := hpl ((Int.toNatChecked ((n : Int).ediv 2)) + j) (by omega)
    rw [lane_add] at h
    unfold writeAt? at h
    simp only [cfgi, Option.bind_eq_bind, Option.bind_some, oki, Option.some.injEq] at h
    exact h.symm
  have member (i : Nat) (hi : i < n) : plan.getD i (0, none) ∈ plan := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact List.getElem_mem _
  have hmem0 (i : Nat) (hi : i < (Int.toNatChecked ((n : Int).ediv 2))) :
      (pa0 + i, u0) ∈ plan := (hget0 i hi) ▸ member i (by omega)
  have hmem1 (i : Nat) (hi : i < (Int.toNatChecked ((n : Int).ediv 2))) :
      (pa1 + i, u1) ∈ plan := (hget1 i hi) ▸ member _ (by omega)
  -- the second half's translation after the first half's store
  have key : ∀ (LO : BitVec (8 * (Int.toNatChecked ((n : Int).ediv 2)))) (t1 : State),
      StorePost s (translate c (memOf s) (accessOf acc true) va) c.ee (Int.toNatChecked ((n :
          Int).ediv 2)) LO t1 →
      t1.regs = s.regs ∧ t1.mem = storeBytes (applyUpdate c.ee s.mem u0) pa0 LO ∧
      (translate c (memOf t1) (accessOf acc true) (va + BitVec.ofNat 64 (Int.toNatChecked ((n :
          Int).ediv 2)))).reads =
        (translate c (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 (Int.toNatChecked ((n :
            Int).ediv 2)))).reads ∧
      ∃ u1', okResult (translate c (memOf t1) (accessOf acc true) (va + BitVec.ofNat 64
          (Int.toNatChecked ((n : Int).ediv 2)))) = some (pa1, u1') ∧
        (u1' = u1 ∨ (u1' = none ∧ u1 = u0)) := by
    intro LO t1 P1
    obtain ⟨alt, halt, pa, a, g, p, hok, hr, hm, -, -, -, -, -⟩ := P1
    rw [alts0, List.mem_singleton] at halt
    subst halt
    cases hok
    -- memory with only the first half's leaf update
    have hB : (translate c (fun x => (applyUpdate c.ee s.mem u0).getD x 0) (accessOf acc true) (va +
        BitVec.ofNat 64 (Int.toNatChecked ((n : Int).ediv 2)))).reads =
          (translate c (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 (Int.toNatChecked ((n :
              Int).ediv 2)))).reads ∧
        ∃ u1', okResult (translate c (fun x => (applyUpdate c.ee s.mem u0).getD x 0) (accessOf acc
            true) (va + BitVec.ofNat 64 (Int.toNatChecked ((n : Int).ediv 2)))) =
          some (pa1, u1') ∧ (u1' = u1 ∨ (u1' = none ∧ u1 = u0)) := by
      cases hu0 : u0 with
      | none => exact ⟨rfl, u1, hpK', .inl rfl⟩
      | some U =>
        rw [memOf_applyUpdate]
        obtain ⟨hr2, hk2⟩ := translate_after_update c (memOf s) (accessOf acc true) va (va +
            BitVec.ofNat 64 (Int.toNatChecked ((n : Int).ediv 2)))
          (alt := ⟨.ok pa0 attrs0 nG0 gp0, u0⟩) (by rw [alts0]; exact List.mem_singleton_self _) rfl
              hu0 hpK'
        refine ⟨hr2, ?_⟩
        rcases hk2 with hk2 | ⟨hu1, hk2⟩
        · exact ⟨u1, hk2, .inl rfl⟩
        · exact ⟨none, hk2, .inr ⟨rfl, hu1⟩⟩
    obtain ⟨hBr, u1', hBok, hBu⟩ := hB
    -- the data bytes are outside the second walk's reads
    have hA : translate c (memOf t1) (accessOf acc true) (va + BitVec.ofNat 64 (Int.toNatChecked ((n
        : Int).ediv 2))) =
        translate c (fun x => (applyUpdate c.ee s.mem u0).getD x 0) (accessOf acc true) (va +
            BitVec.ofNat 64 (Int.toNatChecked ((n : Int).ediv 2))) := by
      apply readSetLocal
      intro a ha j hj
      rw [hBr] at ha
      show (applyUpdate c.ee s.mem u0).getD (a + j) 0 = t1.mem.getD (a + j) 0
      rw [hm, Std.ExtHashMap.getD_eq_getD_getElem?, Std.ExtHashMap.getD_eq_getD_getElem?,
        storeBytes_getElem?_out]
      intro i hi he
      exact hdesc (Int.toNatChecked ((n : Int).ediv 2)) hKlt c I2.cfg a ha j hj (pa0 + i, u0) (hmem0
          i hi) he
    exact ⟨hr, hm, by rw [hA, hBr], u1', by rw [hA]; exact hBok, hBu⟩
  have hall1 : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < (Int.toNatChecked ((n : Int).ediv 2)), isMMIO
          (pa + i) = false) ∧ pa + (Int.toNatChecked ((n : Int).ediv 2)) ≤ 2 ^ 56 := by
    intro alt halt
    rw [alts0, List.mem_singleton] at halt
    subst halt
    refine ⟨pa0, attrs0, nG0, gp0, rfl, fun i hi => hmmio (pa0 + i, u0) (hmem0 i hi), ?_⟩
    have := hwrapP (pa0 + ((Int.toNatChecked ((n : Int).ediv 2)) - 1), u0) (hmem0 ((Int.toNatChecked
        ((n : Int).ediv 2)) - 1) (by omega))
    simp only at this
    omega
  have hadd : Sail.BitVec.addInt va ((Int.toNatChecked ((n : Int).ediv 2)) : Int) = (va +
      BitVec.ofNat 64 (Int.toNatChecked ((n : Int).ediv 2))) := addInt_natCast va (Int.toNatChecked
      ((n : Int).ediv 2))
  have second : ∀ (LO : BitVec (8 * (Int.toNatChecked ((n : Int).ediv 2)))) (t1 : State),
      StorePost s (translate c (memOf s) (accessOf acc true) va) c.ee (Int.toNatChecked ((n :
          Int).ediv 2)) LO t1 →
      InScope t1 (Sail.BitVec.addInt va ((Int.toNatChecked ((n : Int).ediv 2)) : Int)) acc c ∧
      ∀ alt ∈ (translate c (memOf t1) (accessOf acc true) (Sail.BitVec.addInt va ((Int.toNatChecked
          ((n : Int).ediv 2)) : Int))).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < (Int.toNatChecked ((n : Int).ediv 2)),
            isMMIO (pa + i) = false) ∧ pa + (Int.toNatChecked ((n : Int).ediv 2)) ≤ 2 ^ 56 := by
    intro LO t1 P1
    obtain ⟨hr, hm, hrd, u1', hok, -⟩ := key LO t1 P1
    rw [hadd]
    refine ⟨inScope_transport I2 hr hrd (fun x hx => ?_), ?_⟩
    · rw [hm, storeBytes]
      exact foldl_insert_isSome _ (fun (p : Nat × BitVec 8) => p.1) (fun p => p.2) _ x
        (applyUpdate_isSome _ _ _ x hx)
    · have ⟨attrs2, nG2, gp2, alts2⟩ := UserView.okResult_singleton _ pa1 u1' hok
      intro alt halt
      rw [alts2, List.mem_singleton] at halt
      subst halt
      refine ⟨pa1, attrs2, nG2, gp2, rfl, fun i hi => hmmio (pa1 + i, u1) (hmem1 i hi), ?_⟩
      have := hwrapP (pa1 + ((Int.toNatChecked ((n : Int).ediv 2)) - 1), u1) (hmem1
          ((Int.toNatChecked ((n : Int).ediv 2)) - 1) (by omega))
      simp only at this
      omega
  obtain ⟨u, s', hrun, post⟩ := memSet2_pairX_run v I A M hn8 (by rw [← hKn]; exact hal2') hnq hle
      hall1 second
  cases u
  obtain ⟨_, _, t1, -, -, P1, P2⟩ := post
  obtain ⟨_, _, _, _, _, _, _, hr1, -⟩ := P1
  obtain ⟨_, _, _, _, _, _, _, hr2, -⟩ := P2
  exact ⟨s', hrun, hr2.trans hr1⟩

end IsaWitness.Std.Mem.Store
