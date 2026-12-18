/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Memory.Internal.StoreProof
public import IsaWitness.ModelIface.Arch.Memory.Internal.StorePair

/-! # Physical offsets of a short store plan

The low four physical bits distinguish all bytes of any store of at most sixteen bytes. -/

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

private theorem planLow {s : State} {va : BitVec 64} {n : Nat}
    {plan : List (Nat × Option LeafUpdate)} (hp : writePlan s va n = some plan)
    (i : Nat) (hi : i < n) : plan[i]!.1 % 16 = (va.toNat + i) % 16 := by
  unfold writePlan at hp
  have h := mapM_some_getD _ (List.range n) plan default hp i (by simpa using hi)
  simp only [List.getD_eq_getElem?_getD] at h
  have hw : writeAt? s (va + BitVec.ofNat 64 i) (isAligned va n) = some plan[i]! := by
    simpa [List.getElem!_eq_getElem?_getD] using h
  unfold writeAt? at hw
  cases hc : cfgAt s (va + BitVec.ofNat 64 i) with
  | none => simp [hc] at hw
  | some c =>
    simp only [hc, Option.bind_eq_bind, Option.bind_some] at hw
    obtain ⟨a, g, p, he⟩ := UserView.okResult_singleton _ plan[i]!.1 plan[i]!.2 hw
    have off := offsetKept c (memOf s)
      {fetch := false, read := false, write := true, aligned := isAligned va n}
      (va + BitVec.ofNat 64 i) ⟨.ok plan[i]!.1 a g p, plan[i]!.2⟩ _ _ _ _
      (by rw [he]; exact List.mem_singleton_self _) rfl
    have hd : 16 ∣ 2 ^ granuleBits c.tgx :=
      Nat.pow_dvd_pow 2 (Nat.le_trans (by decide : 4 ≤ 12) (granuleBits_ge c.tgx))
    rw [← Nat.mod_mod_of_dvd _ hd, off, Nat.mod_mod_of_dvd _ hd, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega

theorem storePlan_distinct {s : State} {va : BitVec 64} {n : Nat}
    {plan : List (Nat × Option LeafUpdate)} (hp : writePlan s va n = some plan) (hn : n ≤ 16) :
    ∀ i < plan.length, ∀ k < plan.length, plan[i]!.1 = plan[k]!.1 → i = k := by
  have hl : plan.length = n := by
    unfold writePlan at hp
    rw [mapM_length _ _ _ hp, List.length_range]
  intro i hi k hk he
  have h := congrArg (· % 16) he
  rw [planLow hp i (by omega), planLow hp k (by omega)] at h
  omega

end IsaWitness.Std.Mem.Store
