/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Arch.Memory.Internal.StorePair
import IsaWitness.ModelIface.Arch.Memory.Defs.StorePairAlign
public import IsaWitness.Arch.Interface.Memory.Store
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchWord
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchControl
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.WpDet
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFull
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFrame
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopAddr
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Tail
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.S1Top
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Pre
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Igp
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.AFDB
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
import IsaWitness.ModelIface.Arch.Memory.Internal.MemSet2D
public import IsaWitness.ModelIface.Arch.Interface.Defs.UserStorePlan
import IsaWitness.ModelIface.Arch.Memory.Internal.PlanLocality

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
namespace IsaWitness.Std.Mem.Store
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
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


theorem storePlanMem {s t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {pair hi : Bool} {w : BitVec (n * 8)} {C : Cfg} {plan : List (Nat × Option LeafUpdate)}
    (I : InScope s va acc C) (A : ArchExport.Mem.Store.DataStoreAcc acc) (M : MemPremises s)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (pairSize : pair = true → (n = 8 ∨ n = 16) ∧ hi = false)
    (scope : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc C)
    (planEq : ArchExport.Mem.Store.writePlan s va n = some plan)
    (planOk : ArchExport.Mem.Store.PlanOk s va acc n plan)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → isAligned va n = true)
    (hrun : (Mem.Call.writePO va n acc pair hi w).run s = .ok () t ∨
      (hi = false ∧ (Mem.Call.writeP va n acc pair w).run s = .ok () t) ∨
      (pair = false ∧ hi = false ∧ (Mem.Call.write va n acc w).run s = .ok () t)) :
    t.mem = plan.zipIdx.foldl (fun m (p,i) =>
      (applyUpdate C.ee m p.2).insert p.1
        ((w.cast (Nat.mul_comm n 8)).extractLsb' (8 * i) 8)) s.mem := by
  obtain ⟨u,ok,_,_,_,hm,_⟩ := memSet2_plan_holds s va acc n pair hi w C plan I
    ⟨A.data,A.write,A.read,A.plain⟩ M size pairSize scope planEq planOk little ordered
  have he : Mem_set__2 va n acc pair hi w s = .ok () t := by
    rcases hrun with h | ⟨rfl,h⟩ | ⟨rfl,rfl,h⟩
    · exact h
    · simpa only [Mem.Call.run, Mem_set__1, Sail.BitVec.castWidth_eq] using h
    · simpa only [Mem.Call.run, Mem_set, Sail.BitVec.castWidth_eq] using h
  rw [he] at ok
  cases ok
  exact hm

end IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.Leak.PlanProof
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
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


/-- Entry `i` of a write plan is the write translation of `va + i`. -/
theorem writeEntry {s : State} {va : BitVec 64} {n : Nat} {C : Cfg}
    {plan : List (Nat × Option LeafUpdate)} (hplan : Mem.Store.writePlan s va n = some plan)
    (hcfg : ∀ i < n, cfgAt s (va + BitVec.ofNat 64 i) = some C) {i : Nat} (hi : i < n) :
    okResult (translate C (memOf s)
      { fetch := false, read := false, write := true, aligned := Mem.Store.isAligned va n }
      (va + BitVec.ofNat 64 i)) = some (plan.getD i (0, none)) := by
  unfold Mem.Store.writePlan at hplan
  have h := Mem.Store.mapM_some_getD _ (List.range n) plan (0, none) hplan i (by simpa using hi)
  simp only [List.getElem_range, Mem.Store.writeAt?, hcfg i hi, Option.bind_eq_bind,
    Option.bind_some] at h
  exact h


theorem write_length {s : State} {va : BitVec 64} {n : Nat}
    {plan : List (Nat × Option LeafUpdate)} (hp : Mem.Store.writePlan s va n = some plan) :
    plan.length = n := by
  unfold Mem.Store.writePlan at hp
  rw [Mem.Store.mapM_length _ _ _ hp, List.length_range]

theorem storeFold_away (ee : Bool) (values : Nat → BitVec 8) (key : Nat) : ∀ (qs : List (Nat ×
  Option LeafUpdate)) (st : Nat) (m' : Std.ExtHashMap Nat (BitVec 8)),
    (∀ q ∈ qs, q.1 ≠ key) → (∀ q ∈ qs, ∀ U, q.2 = some U → ∀ i < 8, key ≠ U.addr + i) →
    ((qs.zipIdx st).foldl (fun base entry =>
      (applyUpdate ee base entry.1.2).insert entry.1.1 (values entry.2)) m')[key]? = m'[key]? := by
  intro qs
  induction qs with
  | nil => intro _ _ _ _; rfl
  | cons q qs ih =>
    intro st m' h1 h2
    simp only [List.zipIdx_cons, List.foldl_cons]
    rw [ih _ _ (fun r hr => h1 r (List.mem_cons_of_mem _ hr)) (fun r hr => h2 r
      (List.mem_cons_of_mem _ hr)),
      Std.ExtHashMap.getElem?_insert, ite_eq_right (by simp [h1 q List.mem_cons_self])]
    cases hq : q.2 with
    | none => rfl
    | some U =>
      have := Mem.Store.fold_get?_out ee [U] m' key (fun U' hU' i hi => by
        simp only [List.mem_singleton] at hU'
        subst hU'
        exact h2 q List.mem_cons_self U' hq i hi)
      simpa using this

/-- After the store fold, the key written by entry `k` alone (and no leaf update) holds its value.
  -/
theorem storeFold_at (ee : Bool) (values : Nat → BitVec 8) :
    ∀ (plan : List (Nat × Option LeafUpdate)) (start : Nat) (m : Std.ExtHashMap Nat (BitVec 8)) (key
      k : Nat),
      k < plan.length → plan[k]!.1 = key → (∀ j < plan.length, j ≠ k → plan[j]!.1 ≠ key) →
      (∀ p ∈ plan, ∀ U, p.2 = some U → ∀ i < 8, key ≠ U.addr + i) →
      ((plan.zipIdx start).foldl (fun base entry =>
        (applyUpdate ee base entry.1.2).insert entry.1.1 (values entry.2)) m)[key]? = some (values
          (start + k))
  | [], _, _, _, _, hk, _, _, _ => by simp at hk
  | p :: ps, start, m, key, k, hk, hkey, hother, hupd => by
    simp only [List.zipIdx_cons, List.foldl_cons]
    cases k with
    | zero =>
      simp only [List.getElem!_cons_zero] at hkey
      -- later entries neither write `key` nor update over it
      rw [storeFold_away ee values key ps (start + 1) _ (fun q hq => by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
          have := hother (j + 1) (by simp; omega) (by omega)
          simpa [List.getElem!_cons_succ, hj] using this)
        (fun q hq => hupd q (List.mem_cons_of_mem _ hq)),
        Std.ExtHashMap.getElem?_insert, ite_eq_left (by simp [hkey])]
      simp
    | succ k =>
      have := storeFold_at ee values ps (start + 1) ((applyUpdate ee m p.2).insert p.1 (values
        start)) key k
        (by simp at hk; omega) (by simpa using hkey)
        (fun j hj hjk => by simpa using hother (j + 1) (by simp; omega) (by omega))
        (fun q hq => hupd q (List.mem_cons_of_mem _ hq))
      rw [this]
      congr 2
      omega

open Mem.Store
theorem writeLane {s : State} {va : BitVec 64} {n k len : Nat} {c : Cfg}
    {plan : List (Nat × Option LeafUpdate)} {acc : AccessDescriptor}
    (A : StoreAcc acc)
    (hplan : ArchExport.Mem.Store.writePlan s va n = some plan)
    (hcfg : ∀ i < n, cfgAt s (va + BitVec.ofNat 64 i) = some c)
    (ok : ArchExport.Mem.Store.PlanOk s va acc n plan)
    (pos : 0 < len) (bound : k + len ≤ n)
    (qty : inQuantity16 (va + BitVec.ofNat 64 k) len) (small : len ≤ 16) :
    ∃ pa u, okResult (translate c (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 k)) =
      some (pa,u) ∧ (∀ i < len, isMMIO (pa + i) = false) ∧ pa + len ≤ 2 ^ 56 ∧
      ∀ i < len, (pa + i, u) ∈ plan := by
  have fit := inQuantity16_toNat qty pos small
  have pl : writePlan s va n = some plan := by
    unfold writePlan writeAt?
    unfold ArchExport.Mem.Store.writePlan ArchExport.Mem.Store.writeAt? at hplan
    exact hplan
  have entry := writeEntry pl hcfg (i := k) (by omega)
  obtain ⟨pa,u,ep⟩ : ∃ pa u, plan.getD k (0,none) = (pa,u) := ⟨_,_,rfl⟩
  rw [ep] at entry
  have mem (i : Nat) (hi : i < len) : (pa + i,u) ∈ plan := by
    have tr := (translateLaneQ s _ c _ (hcfg k (by omega)) pa u entry i (by omega)).2
    have e := writeEntry pl hcfg (i := k + i) (by omega)
    rw [lane_add, tr, Option.some.injEq] at e
    rw [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [write_length pl]; omega),
      Option.getD_some]
    exact List.getElem_mem _
  refine ⟨pa,u,?_,fun i hi => ok.1 (pa + i,u) (mem i hi),?_,mem⟩
  · have ac : accessOf acc true = { fetch := false, read := false, write := true, aligned := true } := by
      unfold accessOf
      rw [A.read,A.write]
      rcases A.gpr with h | h <;> rw [h] <;> rfl
    rw [ac]
    cases eq : isAligned va n <;> rw [eq] at entry
    · rw [translate_aligned_irrel c (memOf s) false false true _ _ true entry]
      exact entry
    exact entry
  · have h : pa + (len - 1) + 1 ≤ 2 ^ 56 := ok.2.1 (pa + (len - 1),u) (mem (len - 1) (by omega))
    omega

end IsaWitness.Std.Leak.PlanProof
end
