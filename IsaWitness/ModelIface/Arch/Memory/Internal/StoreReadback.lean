/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Memory.Internal.PlanLocality
public import IsaWitness.ModelIface.Arch.Memory.Internal.StoreLocal
public import IsaWitness.ModelIface.Arch.Translate.Internal.PropsWalk
public import IsaWitness.ModelIface.Arch.Fetch.FetchLocal
public import IsaWitness.ModelIface.Arch.Fetch.FetchTransport

/-! # A planned store reads back: footprint bytes (card-kit lane L3, Doug D1999)

After the plan fold of a store (`memSet2_plan`'s memory), an EL0 read of footprint byte `j`
returns the stored byte, provided the plan's PAs are distinct and lie in no descriptor any walk
reads (reviewer-3 A2/B1/B2). The store's own AF/DBM leaf updates move no read-walk read and no
PA (`translate_after_updates`). -/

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

private theorem fold_away (ee : Bool) (values : Nat → BitVec 8) (key : Nat) :
    ∀ (qs : List (Nat × Option LeafUpdate)) (st : Nat) (m : Std.ExtHashMap Nat (BitVec 8)),
    (∀ q ∈ qs, q.1 ≠ key) →
    (∀ q ∈ qs, ∀ U, q.2 = some U → ∀ i < 8, key ≠ U.addr + i) →
    ((qs.zipIdx st).foldl (fun base entry =>
      (applyUpdate ee base entry.1.2).insert entry.1.1 (values entry.2)) m)[key]? = m[key]? := by
  intro qs
  induction qs with
  | nil => intro _ _ _ _; rfl
  | cons q qs ih =>
    intro st m h1 h2
    simp only [List.zipIdx_cons, List.foldl_cons]
    rw [ih _ _ (fun r hr => h1 r (List.mem_cons_of_mem _ hr)) (fun r hr => h2 r
      (List.mem_cons_of_mem _ hr)),
      Std.ExtHashMap.getElem?_insert, ite_eq_right (by simp [h1 q List.mem_cons_self])]
    cases hq : q.2 with
    | none => rfl
    | some U =>
      have := fold_get?_out ee [U] m key (fun U' hU' i hi => by
        simp only [List.mem_singleton] at hU'
        subst hU'
        exact h2 q List.mem_cons_self _ hq i hi)
      simpa [applyUpdate] using this

private theorem fold_at (ee : Bool) (values : Nat → BitVec 8) :
    ∀ (plan : List (Nat × Option LeafUpdate)) (start : Nat) (m : Std.ExtHashMap Nat (BitVec 8))
      (key k : Nat),
      k < plan.length → plan[k]!.1 = key →
      (∀ j < plan.length, j ≠ k → plan[j]!.1 ≠ key) →
      (∀ p ∈ plan, ∀ U, p.2 = some U → ∀ i < 8, key ≠ U.addr + i) →
      ((plan.zipIdx start).foldl (fun base entry =>
        (applyUpdate ee base entry.1.2).insert entry.1.1 (values entry.2)) m)[key]? =
          some (values (start + k))
  | [], _, _, _, _, hk, _, _, _ => by simp at hk
  | p :: ps, start, m, key, k, hk, hkey, hother, hupd => by
    simp only [List.zipIdx_cons, List.foldl_cons]
    cases k with
    | zero =>
      simp only [List.getElem!_cons_zero] at hkey
      rw [fold_away ee values key ps (start + 1) _ (fun q hq => by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
          have := hother (j + 1) (by simp; omega) (by omega)
          simpa [List.getElem!_cons_succ, hj] using this)
        (fun q hq => hupd q (List.mem_cons_of_mem _ hq)),
        Std.ExtHashMap.getElem?_insert, ite_eq_left (by simp [hkey])]
      simp
    | succ k =>
      have := fold_at ee values ps (start + 1)
        ((applyUpdate ee m p.2).insert p.1 (values start)) key k
        (by simp at hk; omega) (by simpa using hkey)
        (fun j hj hjk => by simpa using hother (j + 1) (by simp; omega) (by omega))
        (fun q hq => hupd q (List.mem_cons_of_mem _ hq))
      rw [this]
      congr 2
      omega

/-- **Footprint read-back after a planned store.** -/
theorem storeFold_readback {s t : State} {va : BitVec 64} {n j : Nat} {c : Cfg}
    {plan : List (Nat × Option LeafUpdate)} (values : Nat → BitVec 8)
    (hplan : writePlan s va n = some plan)
    (hcfg : ∀ i < n, cfgAt s (va + BitVec.ofNat 64 i) = some c) (regs : t.regs = s.regs)
    (mem : t.mem = plan.zipIdx.foldl (fun base entry =>
      (applyUpdate c.ee base entry.1.2).insert entry.1.1 (values entry.2)) s.mem)
    (hmmio : ∀ p ∈ plan, isMMIO p.1 = false)
    (uniq : ∀ i < plan.length, ∀ k < plan.length, plan[i]!.1 = plan[k]!.1 → i = k)
    (away : ∀ p ∈ plan, ∀ (y : BitVec 64) (c' : Cfg) (acc : Access), cfgAt s y = some c' →
      ∀ d ∈ (translate c' (memOf s) acc y).reads, ∀ i < 8, p.1 ≠ d + i)
    (hj : j < n) (hpa : el0ReadPA? s (va + BitVec.ofNat 64 j) = some plan[j]!.1) :
    el0ReadByte? t (va + BitVec.ofNat 64 j) = some (values j) := by
  have hlen : plan.length = n := by
    unfold writePlan at hplan; rw [mapM_length _ _ _ hplan, List.length_range]
  have hmemj : plan[j]! ∈ plan := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact List.getElem_mem _
  have hcx := hcfg j hj
  have cfgT : cfgAt t (va + BitVec.ofNat 64 j) = cfgAt s (va + BitVec.ofNat 64 j) :=
    IsaWitness.Std.Translate.Proof.cfgAt_regs_only s t _ regs
  have hv := writePlan_validUpdates hplan hcfg
  have after := translate_after_updates c (memOf s) (plan.filterMap Prod.snd) hv readAccess
    (va + BitVec.ofNat 64 j)
  have tr : translate c (memOf t) readAccess (va + BitVec.ofNat 64 j) =
      translate c (applyUs c.ee (memOf s) (plan.filterMap Prod.snd)) readAccess
        (va + BitVec.ofNat 64 j) := by
    apply IsaWitness.Std.Translate.readSetLocal
    intro a ha i hi
    rw [after.1] at ha
    rw [show memOf s = fun a => s.mem.getD a 0 from rfl, ← memOf_fold]
    have e := storeFold_outside_data c.ee values plan (a + i) s.mem
      (fun p hp he => away p hp _ c readAccess hcx a ha i hi he)
    simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, mem]
    simp only [Std.ExtHashMap.get?_eq_getElem?] at e
    rw [e]
  have hpaS : (okResult (translate c (memOf s) readAccess (va + BitVec.ofNat 64 j))).map
      Prod.fst = some plan[j]!.1 := by
    unfold el0ReadPA? at hpa
    rw [hcx] at hpa
    simp only [Option.bind_eq_bind, Option.bind_some] at hpa
    unfold readAccess
    cases h : okResult (translate c (memOf s)
        { fetch := false, read := true, write := false, aligned := true }
        (va + BitVec.ofNat 64 j)) with
    | none => rw [h] at hpa; simp at hpa
    | some z => rw [h] at hpa; simpa using hpa
  have hpaT : (okResult (translate c (memOf t) readAccess (va + BitVec.ofNat 64 j))).map
      Prod.fst = some plan[j]!.1 := by rw [tr, after.2, hpaS]
  obtain ⟨u', hok⟩ : ∃ u',
      okResult (translate c (memOf t) readAccess (va + BitVec.ofNat 64 j)) =
        some (plan[j]!.1, u') := by
    cases h : okResult (translate c (memOf t) readAccess (va + BitVec.ofNat 64 j)) with
    | none => rw [h] at hpaT; simp at hpaT
    | some z =>
      rw [h] at hpaT
      obtain ⟨p, u⟩ := z
      simp only [Option.map_some, Option.some.injEq] at hpaT
      exact ⟨u, by rw [hpaT]⟩
  have out : UserView.OutsideLeafWrite u' plan[j]!.1 := by
    intro U hU i hi he
    subst hU
    have hr := upd_in_reads c (memOf t) readAccess _ hok
    rw [tr, after.1] at hr
    exact away _ hmemj _ c readAccess hcx U.addr hr i hi he.symm
  have upd : ∀ p ∈ plan, ∀ U, p.2 = some U → ∀ i < 8, plan[j]!.1 ≠ U.addr + i := by
    intro p hp U hU i hi
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    have hp' := hplan
    unfold writePlan at hp'
    have e := mapM_some_getD _ (List.range n) plan (0, none) hp' k (by simpa [hlen] using hk)
    simp only [List.getElem_range, writeAt?, hcfg k (by omega), Option.bind_eq_bind,
      Option.bind_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
      Option.getD_some] at e
    have e' : okResult (translate c (memOf s)
        { fetch := false, read := false, write := true, aligned := isAligned va n }
        (va + BitVec.ofNat 64 k)) = some (plan[k].1, some U) := by rw [e, ← hU]
    exact away _ hmemj _ c _ (hcfg k (by omega)) U.addr (upd_in_reads _ _ _ _ e') i hi
  have byte : t.mem[plan[j]!.1]? = some (values j) := by
    rw [mem]
    have := fold_at c.ee values plan 0 s.mem plan[j]!.1 j (by omega) rfl
      (fun k hk hne he => hne (uniq k hk j (by omega) he)) upd
    simpa using this
  unfold el0ReadByte?
  rw [cfgT, hcx]
  have ram := hmmio _ hmemj
  unfold readAccess at hok
  simp only [Option.bind_eq_bind, Option.bind_some, hok, need, ram, Bool.not_false,
    ite_true, Std.ExtHashMap.get?_eq_getElem?,
    UserView.applyUpdate_get?_outside c.ee t.mem u' _ out,
    byte]

end IsaWitness.Std.Mem.Store
