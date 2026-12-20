/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Disjoint
public import IsaWitness.ModelIface.Arch.Interface.OriginsSupply
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.SideSync

@[expose] public noncomputable section
/-!
# D2731: `TakenMem` invariant preservation under classified writes and walk leaf updates

* `TakenMem s m`: `TakenInv s {s with mem := m}` — reuses `WalkDisj/Disjoint.lean`'s
  `takenInv_reads_eq`, `isEl0ReadByte_before`, `isEl0DataByte_before`, and `isWalkByte_before`
  directly.
* `takenMem_refl`: `TakenMem s s.mem`.
* `takenMem_applyEvent_el0`: writing bytes that are `OkWritePage s` and `IsEl0ReadByte s`
  preserves `TakenMem s` under `ReadDescDisj s`.
* `translate_memRead_in_walkByte`: twin of `translate_memWrite_in_walkByte` for `.memRead`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Translate
open IsaWitness.Std.Cycle
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.Thread
open IsaWitness.ModelIface.Arch.Interface.OriginsSupply

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj
set_option autoImplicit false

/-- Shadow trace memory `m` satisfies `TakenInv` relative to initial state `s`. -/
def TakenMem (s : State) (m : Mem) : Prop :=
  TakenInv s {s with mem := m}

theorem descStep_refl (c : Cfg) (d : BitVec 64) : DescStep c d d :=
  ⟨fun _ _ _ => rfl, fun h => h, fun _ => rfl, Or.inr rfl⟩

theorem descStep_trans {c : Cfg} {d1 d2 d3 : BitVec 64}
    (h12 : DescStep c d1 d2) (h23 : DescStep c d2 d3) : DescStep c d1 d3 := by
  refine ⟨fun k hk7 hk10 => (h23.1 k hk7 hk10).trans (h12.1 k hk7 hk10),
    fun h10 => h23.2.1 (h12.2.1 h10),
    fun hha => (h23.2.2.1 hha).trans (h12.2.2.1 hha), ?_⟩
  rcases h12.2.2.2 with hdbm | h7
  · exact Or.inl hdbm
  · rcases h23.2.2.2 with hdbm2 | h7'
    · left
      unfold Cfg.dbmWritable at hdbm2 ⊢
      have h51 : d2.toNat.testBit 51 = d1.toNat.testBit 51 := h12.1 51 (by omega) (by omega)
      rwa [h51] at hdbm2
    · exact Or.inr (h7'.trans h7)

theorem takenMem_refl (s : State) : TakenMem s s.mem := by
  refine ⟨rfl, fun a hne => absurd rfl hne, fun va c acc hc d hd => descStep_refl c _, fun _ h => h⟩

/-- Helper: `readDesc` only depends on the 8 bytes `[d, d + 8)`. -/
theorem readDesc_eq_of_bytes {m1 m2 : PhysMem} {ee : Bool} {d : Nat}
    (h : ∀ i < 8, m1 (d + i) = m2 (d + i)) :
    readDesc m1 ee d = readDesc m2 ee d := by
  unfold readDesc
  have hfold : ∀ (sh : Nat → Nat) (k : Nat) (acc : Nat), k ≤ 8 →
      (List.range k).foldl (fun acc i => acc ||| (m1 (d + i)).toNat <<< sh i) acc =
      (List.range k).foldl (fun acc i => acc ||| (m2 (d + i)).toNat <<< sh i) acc := by
    intro sh k
    induction k with
    | zero => intro acc _; rfl
    | succ k ih =>
      intro acc hk
      rw [List.range_succ, List.foldl_append, List.foldl_append,
          List.foldl_cons, List.foldl_nil, List.foldl_cons, List.foldl_nil]
      rw [ih acc (by omega), h k (by omega)]
  dsimp only
  rw [hfold (fun i => 8 * i) 8 0 (Nat.le_refl 8),
      hfold (fun i => 8 * (7 - i)) 8 0 (Nat.le_refl 8)]

private theorem foldl_insert_get?_of_not_mem {l : List (Nat × BitVec 8)} {m : Mem} {a : Nat}
    (h : ∀ p ∈ l, p.1 ≠ a) :
    (l.foldl (fun m p => m.insert p.1 p.2) m).get? a = m.get? a := by
  induction l generalizing m with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    rw [ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    have hne : p.1 ≠ a := h p (List.mem_cons_self ..)
    simp [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, hne]

private theorem foldl_insert_isSome {l : List (Nat × BitVec 8)} {m : Mem} {a : Nat}
    (h : (m.get? a).isSome) :
    ((l.foldl (fun m p => m.insert p.1 p.2) m).get? a).isSome := by
  induction l generalizing m with
  | nil => exact h
  | cons p ps ih =>
    simp only [List.foldl_cons]
    apply ih
    by_cases heq : p.1 = a
    · subst heq; simp [Std.ExtHashMap.get?_eq_getElem?]
    · simp [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, heq] at h ⊢
      exact h

private theorem foldl_insert_ne_imp_mem {l : List (Nat × BitVec 8)} {m : Mem} {a : Nat}
    (hne : (l.foldl (fun m p => m.insert p.1 p.2) m).get? a ≠ m.get? a) :
    ∃ p ∈ l, p.1 = a := by
  apply Classical.byContradiction
  intro h
  apply hne
  apply foldl_insert_get?_of_not_mem
  intro p hp heq
  exact h ⟨p, hp, heq⟩

/-- Writing bytes that are `OkWritePage s` and `IsEl0ReadByte s` preserves `TakenMem s` under
`ReadDescDisj s`. -/
theorem takenMem_applyEvent_el0 {s : State} {m : Mem}
    (hinv : TakenMem s m) (hdis : ReadDescDisj s)
    {e : Sail.ConcurrencyInterfaceV1.Event}
    (hw : match e with
      | .memWrite pa n _ _ (some _) _ =>
        ∀ a, pa ≤ a → a < pa + n → OkWritePage s a ∧ IsEl0ReadByte s a
      | _ => True) :
    TakenMem s (applyEvent m e) := by
  cases e with
  | memWrite pa n va kd v tag =>
    cases v with
    | none => exact hinv
    | some val =>
      dsimp only [applyEvent]
      have hmem_range : ∀ p ∈ writeList pa n val, pa ≤ p.1 ∧ p.1 < pa + n := by
        intro p hp
        unfold writeList at hp
        rw [List.mem_ofFn] at hp
        obtain ⟨i, rfl⟩ := hp
        exact ⟨by omega, by omega⟩
      refine ⟨rfl, ?_, ?_, ?_⟩
      · intro a hne
        by_cases h1 : (List.foldl (fun m p => m.insert p.1 p.2) m (writeList pa n val)).get? a = m.get? a
        · exact hinv.2.1 a (by rwa [← h1])
        · obtain ⟨p, hp, hpa⟩ := foldl_insert_ne_imp_mem h1
          have ⟨hlo, hhi⟩ := hmem_range p hp
          subst hpa
          exact Or.inl (hw p.1 hlo hhi).1
      · intro x c acc hc d hd
        have hsame : ∀ i < 8,
            (memOf {s with mem := List.foldl (fun m p => m.insert p.1 p.2) m (writeList pa n val)}) (d + i) =
            (memOf {s with mem := m}) (d + i) := by
          intro i hi
          have hnot : ∀ p ∈ writeList pa n val, p.1 ≠ d + i := by
            intro p hp heq
            have ⟨hlo, hhi⟩ := hmem_range p hp
            have hread : IsEl0ReadByte s (d + i) := by rw [← heq]; exact (hw p.1 hlo hhi).2
            have hwalk : IsWalkByte s (d + i) := isWalkByte_of_any_read hc hd (by omega) (by omega)
            exact el0ReadByte_disj_walkByte hdis hread hwalk
          unfold memOf
          dsimp only
          rw [Std.ExtHashMap.getD_eq_getD_getElem?, Std.ExtHashMap.getD_eq_getD_getElem?,
              ← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?,
              foldl_insert_get?_of_not_mem hnot]
        rw [readDesc_eq_of_bytes hsame]
        exact hinv.2.2.1 x c acc hc d hd
      · intro a ha
        exact foldl_insert_isSome (hinv.2.2.2 a ha)
  | _ => exact hinv

/-- Non-faulting, non-first-faulting translation scope (matches `InScopeV2`). -/
abbrev SupplyScopeV2 (s : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Cfg) : Prop :=
  SupplyScopeNF s va acc c ∧ acc.nonfault = false ∧ acc.firstfault = false

theorem translate_memRead_in_reads (hTE : SupplyTranslateEquiv)
    {s s' : State} {va : BitVec 64} {acc : AccessDescriptor} {aligned : Bool} {size : Int}
    {c : Cfg} {ad : AddressDescriptor}
    (hscope : SupplyScopeV2 s va acc c)
    (hrun : AArch64_TranslateAddress va acc aligned size s = .ok ad s')
    {pa n : Nat} {va' : Option Nat} {kd : Access_kind ArmFull.arm_acc_type}
    {tag : Bool}
    (he : Sail.ConcurrencyInterfaceV1.Event.memRead pa n va' kd tag ∈
      newEvents s (AArch64_TranslateAddress va acc aligned size s)) :
    pa ∈ (translate c (memOf s) ⟨false, true, false, true⟩ va).reads ∧ n = 8 := by
  obtain ⟨ad0, s0, hrun0, alt, halt, _, _, _, evs, hevs, hacc, _, _, _⟩ :=
    hTE s va acc aligned size c hscope.1 hscope.2.1 hscope.2.2
  rw [hrun] at hrun0
  cases hrun0
  have he' : Sail.ConcurrencyInterfaceV1.Event.memRead pa n va' kd tag ∈ evs := by
    have hnd : newEvents s (AArch64_TranslateAddress va acc aligned size s) = evs := by
      rw [hrun]; exact newEvents_of hevs
    rwa [hnd] at he
  have hm : (false, pa, n) ∈
      accessesOf (translate c (memOf s) (accessOf acc aligned) va) alt.update := by
    rw [← hacc]
    unfold memAccesses
    rw [List.mem_filterMap]
    exact ⟨Sail.ConcurrencyInterfaceV1.Event.memRead pa n va' kd tag, he', rfl⟩
  unfold accessesOf at hm
  rw [List.mem_append, List.mem_map] at hm
  rcases hm with ⟨d, hd, hpair⟩ | hupd
  · simp only [Prod.mk.injEq] at hpair
    exact ⟨reads_subset_read c (memOf s) (accessOf acc aligned) va (hpair.2.1 ▸ hd),
      hpair.2.2.symm⟩
  · cases hu : alt.update with
    | none => rw [hu] at hupd; simp at hupd
    | some u =>
      rw [hu] at hupd
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hupd
      rcases hupd with ⟨_, rfl, rfl⟩ | ⟨hfalse, _, _⟩
      · exact ⟨update_addr_mem_reads c (memOf s) (accessOf acc aligned) va halt hu, rfl⟩
      · cases hfalse

/-- Every `.memRead` logged by `AArch64_TranslateAddress` in an in-scope state reads only
`IsWalkByte s` bytes. -/
theorem translate_memRead_in_walkByte (hTE : SupplyTranslateEquiv)
    {s s' : State} {va : BitVec 64} {acc : AccessDescriptor} {aligned : Bool} {size : Int}
    {c : Cfg} {ad : AddressDescriptor}
    (hscope : SupplyScopeV2 s va acc c)
    (hrun : AArch64_TranslateAddress va acc aligned size s = .ok ad s')
    {pa n : Nat} {va' : Option Nat} {kd : Access_kind ArmFull.arm_acc_type}
    {tag : Bool}
    (he : Sail.ConcurrencyInterfaceV1.Event.memRead pa n va' kd tag ∈
      newEvents s (AArch64_TranslateAddress va acc aligned size s))
    {a : Nat} (hlo : pa ≤ a) (hhi : a < pa + n) : IsWalkByte s a := by
  obtain ⟨hr, rfl⟩ := translate_memRead_in_reads hTE hscope hrun he
  exact ⟨va, c, pa, hscope.1.cfg, hr, hlo, hhi⟩

end IsaWitness.Std.MemModel.Bridge.WalkDisj
