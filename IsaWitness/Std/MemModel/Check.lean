/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.RelLemmas
public import IsaWitness.Std.MemModel.Cat.AArch64

/-!
# Decidable Boolean Checker and Soundness/Completeness Proof (M4)

Computable checker `checkConsistent : Variant -> FinExec n -> Bool` over finite
candidate executions `FinExec n`, with exact reflection theorem:

  `checkConsistent_iff : checkConsistent v ex = true ↔ Cat.Consistent v ex.toCandidateExec`

Uses `decide` (never `native_decide`), zero `sorry`, no Mathlib, standard axioms only.
`BSet n` and `BRel n` are concrete materialized arrays (`Array Bool` and
`Array (Array Bool)`), preventing eta-expansion recomputation in compiled code
while keeping reflection proofs trivial via `get_ofFn`.
-/
namespace IsaWitness.Std.MemModel

set_option autoImplicit false
@[expose] public section

/-! ## Concrete materialized Boolean sets and relations on `Fin n` -/

structure BSet (n : Nat) where
  get : Fin n → Bool

def BSet.ofFn {n : Nat} (f : Fin n → Bool) : BSet n := ⟨f⟩

def BSet.memo {n : Nat} (S : BSet n) : BSet n :=
  let a := Array.ofFn S.get
  ⟨fun i => a[i.val]'(by simp [a])⟩

theorem BSet.get_ofFn {n : Nat} (f : Fin n → Bool) (i : Fin n) :
    (BSet.ofFn f).get i = f i := rfl

theorem BSet.get_memo {n : Nat} (S : BSet n) (i : Fin n) :
    S.memo.get i = S.get i := by simp [BSet.memo]

structure BRel (n : Nat) where
  get : Fin n → Fin n → Bool

def BRel.ofFn {n : Nat} (f : Fin n → Fin n → Bool) : BRel n := ⟨f⟩

def BRel.memo {n : Nat} (r : BRel n) : BRel n :=
  let a := Array.ofFn (fun i : Fin n => Array.ofFn (fun j : Fin n => r.get i j))
  ⟨fun i j => (a[i.val]'(by simp [a]))[j.val]'(by simp [a])⟩

theorem BRel.get_ofFn {n : Nat} (f : Fin n → Fin n → Bool) (i j : Fin n) :
    (BRel.ofFn f).get i j = f i j := rfl

theorem BRel.get_memo {n : Nat} (r : BRel n) (i j : Fin n) :
    r.memo.get i j = r.get i j := by simp [BRel.memo]

def toESet {n : Nat} (S : BSet n) : ESet (Fin n) := fun i => S.get i = true
def toRel {n : Nat} (r : BRel n) : Rel (Fin n) := fun i j => r.get i j = true

def finAny {n : Nat} (p : Fin n → Bool) : Bool := (List.finRange n).any p
def finAll {n : Nat} (p : Fin n → Bool) : Bool := (List.finRange n).all p

theorem finAny_eq_true {n : Nat} (p : Fin n → Bool) :
    finAny p = true ↔ ∃ i : Fin n, p i = true := by
  simp [finAny, List.mem_finRange]

theorem finAll_eq_true {n : Nat} (p : Fin n → Bool) :
    finAll p = true ↔ ∀ i : Fin n, p i = true := by
  simp [finAll, List.mem_finRange]

/-! ## Boolean set & relation combinators -/

def bsEmpty {n : Nat} : BSet n := BSet.ofFn (fun _ => false)
def bsInter {n : Nat} (A B : BSet n) : BSet n := BSet.ofFn (fun i => A.get i && B.get i)
def bsUnion {n : Nat} (A B : BSet n) : BSet n := BSet.ofFn (fun i => A.get i || B.get i)
def bsDiff {n : Nat} (A B : BSet n) : BSet n := BSet.ofFn (fun i => A.get i && !B.get i)
def bsCompl {n : Nat} (A : BSet n) : BSet n := BSet.ofFn (fun i => !A.get i)

def brEmpty {n : Nat} : BRel n := BRel.ofFn (fun _ _ => false)
def brId {n : Nat} : BRel n := BRel.ofFn (fun i j => i == j)
def brIdOn {n : Nat} (S : BSet n) : BRel n := BRel.ofFn (fun i j => (i == j) && S.get i)
def brUnion {n : Nat} (r s : BRel n) : BRel n := BRel.ofFn (fun i j => r.get i j || s.get i j)
def brInter {n : Nat} (r s : BRel n) : BRel n := BRel.ofFn (fun i j => r.get i j && s.get i j)
def brDiff {n : Nat} (r s : BRel n) : BRel n := BRel.ofFn (fun i j => r.get i j && !s.get i j)
def brComp {n : Nat} (r s : BRel n) : BRel n :=
  (BRel.ofFn (fun i j => finAny (fun k => r.get i k && s.get k j))).memo
def brInv {n : Nat} (r : BRel n) : BRel n := BRel.ofFn (fun i j => r.get j i)
def brOpt {n : Nat} (r : BRel n) : BRel n := brUnion r brId
def brDom {n : Nat} (r : BRel n) : BSet n := BSet.ofFn (fun i => finAny (fun j => r.get i j))
def brRan {n : Nat} (r : BRel n) : BSet n := BSet.ofFn (fun j => finAny (fun i => r.get i j))
def brDomRestrict {n : Nat} (S : BSet n) (r : BRel n) : BRel n :=
  BRel.ofFn (fun i j => S.get i && r.get i j)

def brRanRestrict {n : Nat} (r : BRel n) (S : BSet n) : BRel n :=
  BRel.ofFn (fun i j => r.get i j && S.get j)

def brRestrict {n : Nat} (A : BSet n) (r : BRel n) (B : BSet n) : BRel n :=
  BRel.ofFn (fun i j => A.get i && r.get i j && B.get j)

def brIntervening {n : Nat} (S : BSet n) (r : BRel n) : BRel n :=
  brComp (brRanRestrict r S) r

def brIrrefl {n : Nat} (r : BRel n) : Bool := finAll (fun i => !r.get i i)
def brEmptyRel {n : Nat} (r : BRel n) : Bool := finAll (fun i => finAll (fun j => !r.get i j))

/-! ## Transitive closure via iterated squaring on `Fin n` -/

/-- `brSquarePow r k` computes all paths of length `1 .. 2^k`. -/
def brSquarePow {n : Nat} (r : BRel n) : Nat → BRel n
  | 0 => r.memo
  | k + 1 =>
      let s := brSquarePow r k
      (brUnion s (brComp s s)).memo

/-- Transitive closure on `Fin n`: `Nat.log2 n + 1` squarings covers all lengths `≤ n`. -/
def brPlus {n : Nat} (r : BRel n) : BRel n :=
  brSquarePow r (Nat.log2 n + 1)

/-! ## Exact reflection theorems (`Bool` ↔ `Prop`) -/

theorem toESet_ext {n : Nat} {A : BSet n} {P : ESet (Fin n)}
    (h : ∀ i, A.get i = true ↔ P i) : toESet A = P := by
  funext i; exact propext (h i)

theorem toRel_ext {n : Nat} {r : BRel n} {R : Rel (Fin n)}
    (h : ∀ i j, r.get i j = true ↔ R i j) : toRel r = R := by
  funext i j; exact propext (h i j)

theorem bsEmpty_eq {n : Nat} : toESet (@bsEmpty n) = sEmpty :=
  toESet_ext (fun i => by simp [bsEmpty, BSet.get_ofFn, sEmpty])

theorem bsInter_eq {n : Nat} (A B : BSet n) :
    toESet (bsInter A B) = sInter (toESet A) (toESet B) :=
  toESet_ext (fun i => by simp [bsInter, BSet.get_ofFn, sInter, toESet])

theorem bsUnion_eq {n : Nat} (A B : BSet n) :
    toESet (bsUnion A B) = sUnion (toESet A) (toESet B) :=
  toESet_ext (fun i => by simp [bsUnion, BSet.get_ofFn, sUnion, toESet])

theorem bsDiff_eq {n : Nat} (A B : BSet n) :
    toESet (bsDiff A B) = sDiff (toESet A) (toESet B) :=
  toESet_ext (fun i => by simp [bsDiff, BSet.get_ofFn, sDiff, toESet])

theorem bsCompl_eq {n : Nat} (A : BSet n) :
    toESet (bsCompl A) = sCompl (toESet A) :=
  toESet_ext (fun i => by simp [bsCompl, BSet.get_ofFn, sCompl, toESet])

theorem brEmpty_eq {n : Nat} : toRel (@brEmpty n) = rEmpty :=
  toRel_ext (fun i j => by simp [brEmpty, BRel.get_ofFn, rEmpty])

theorem brId_eq {n : Nat} : toRel (@brId n) = rId :=
  toRel_ext (fun i j => by simp [brId, BRel.get_ofFn, rId])

theorem brIdOn_eq {n : Nat} (S : BSet n) :
    toRel (brIdOn S) = rIdOn (toESet S) :=
  toRel_ext (fun i j => by simp [brIdOn, BRel.get_ofFn, rIdOn, toESet])

theorem brUnion_eq {n : Nat} (r s : BRel n) :
    toRel (brUnion r s) = rUnion (toRel r) (toRel s) :=
  toRel_ext (fun i j => by simp [brUnion, BRel.get_ofFn, rUnion, toRel])

theorem brInter_eq {n : Nat} (r s : BRel n) :
    toRel (brInter r s) = rInter (toRel r) (toRel s) :=
  toRel_ext (fun i j => by simp [brInter, BRel.get_ofFn, rInter, toRel])

theorem brDiff_eq {n : Nat} (r s : BRel n) :
    toRel (brDiff r s) = rDiff (toRel r) (toRel s) :=
  toRel_ext (fun i j => by simp [brDiff, BRel.get_ofFn, rDiff, toRel])

theorem brComp_eq {n : Nat} (r s : BRel n) :
    toRel (brComp r s) = rComp (toRel r) (toRel s) :=
  toRel_ext (fun i j => by simp [brComp, BRel.get_memo, BRel.get_ofFn, finAny_eq_true, rComp,
      toRel])

theorem brInv_eq {n : Nat} (r : BRel n) :
    toRel (brInv r) = rInv (toRel r) :=
  toRel_ext (fun i j => by simp [brInv, BRel.get_ofFn, rInv, toRel])

theorem brOpt_eq {n : Nat} (r : BRel n) :
    toRel (brOpt r) = rOpt (toRel r) := by
  simp [brOpt, rOpt, brUnion_eq, brId_eq]

theorem brDom_eq {n : Nat} (r : BRel n) :
    toESet (brDom r) = rDom (toRel r) :=
  toESet_ext (fun i => by simp [brDom, BSet.get_ofFn, finAny_eq_true, rDom, toRel])

theorem brRan_eq {n : Nat} (r : BRel n) :
    toESet (brRan r) = rRan (toRel r) :=
  toESet_ext (fun j => by simp [brRan, BSet.get_ofFn, finAny_eq_true, rRan, toRel])

theorem brDomRestrict_eq {n : Nat} (S : BSet n) (r : BRel n) :
    toRel (brDomRestrict S r) = rComp (rIdOn (toESet S)) (toRel r) := by
  apply toRel_ext; intro i j
  simp only [brDomRestrict, BRel.get_ofFn, Bool.and_eq_true, rComp, rIdOn, toESet, toRel]
  constructor
  · intro ⟨hs, hr⟩; exact ⟨i, ⟨rfl, hs⟩, hr⟩
  · intro ⟨k, ⟨hik, hs⟩, hr⟩; subst hik; exact ⟨hs, hr⟩

theorem brRanRestrict_eq {n : Nat} (r : BRel n) (S : BSet n) :
    toRel (brRanRestrict r S) = rComp (toRel r) (rIdOn (toESet S)) := by
  apply toRel_ext; intro i j
  simp only [brRanRestrict, BRel.get_ofFn, Bool.and_eq_true, rComp, rIdOn, toESet, toRel]
  constructor
  · intro ⟨hr, hs⟩; exact ⟨j, hr, ⟨rfl, hs⟩⟩
  · intro ⟨k, hr, ⟨hkj, hs⟩⟩; subst hkj; exact ⟨hr, hs⟩

theorem brRestrict_eq {n : Nat} (A : BSet n) (r : BRel n) (B : BSet n) :
    toRel (brRestrict A r B) = rComp (rComp (rIdOn (toESet A)) (toRel r)) (rIdOn (toESet B)) := by
  apply toRel_ext; intro i j
  simp only [brRestrict, BRel.get_ofFn, Bool.and_eq_true, rComp, rIdOn, toESet, toRel]
  constructor
  · intro ⟨⟨ha, hr⟩, hb⟩; exact ⟨j, ⟨i, ⟨rfl, ha⟩, hr⟩, ⟨rfl, hb⟩⟩
  · intro ⟨k, ⟨m, ⟨him, ha⟩, hr⟩, ⟨hkj, hb⟩⟩; subst him; subst hkj; exact ⟨⟨ha, hr⟩, hb⟩

theorem brIntervening_eq {n : Nat} (S : BSet n) (r : BRel n) :
    toRel (brIntervening S r) = intervening (toESet S) (toRel r) := by
  simp [brIntervening, intervening, brComp_eq, brRanRestrict_eq]

theorem brIrrefl_iff {n : Nat} (r : BRel n) :
    brIrrefl r = true ↔ Irreflexive (toRel r) := by
  simp [brIrrefl, finAll_eq_true, Irreflexive, toRel]

theorem brEmptyRel_iff {n : Nat} (r : BRel n) :
    brEmptyRel r = true ↔ EmptyRel (toRel r) := by
  simp [brEmptyRel, finAll_eq_true, EmptyRel, toRel]

/-! ## Exact soundness & completeness of `brPlus` -/

theorem brSquarePow_sound {n : Nat} (r : BRel n) :
    ∀ k i j, (brSquarePow r k).get i j = true → TransGen (toRel r) i j
  | 0, i, j, h => by rw [brSquarePow, BRel.get_memo] at h; exact TransGen.single h
  | k + 1, i, j, h => by
      rw [brSquarePow, BRel.get_memo] at h
      have h' : rUnion (toRel (brSquarePow r k)) (toRel (brComp (brSquarePow r k) (brSquarePow r
          k))) i j := by
        rw [← brUnion_eq]; exact h
      cases h' with
      | inl h1 => exact brSquarePow_sound r k i j h1
      | inr h2 =>
          rw [brComp_eq] at h2
          rcases h2 with ⟨m, hm1, hm2⟩
          exact TransGen.trans (brSquarePow_sound r k i m hm1) (brSquarePow_sound r k m j hm2)

/-- Bounded-length paths (`1 ≤ steps ≤ bound`). -/
inductive PathLe {α : Type} (r : Rel α) : Nat → α → α → Prop where
  | single {k : Nat} {a b : α} (hk : 1 ≤ k) : r a b → PathLe r k a b
  | step {k : Nat} {a b c : α} : PathLe r k a b → r b c → PathLe r (k + 1) a c

theorem PathLe.mono {α : Type} {r : Rel α} {k₁ k₂ : Nat} (h : k₁ ≤ k₂) {a b : α}
    (p : PathLe r k₁ a b) : PathLe r k₂ a b := by
  induction p generalizing k₂ with
  | single hk hr => exact PathLe.single (Nat.le_trans hk h) hr
  | @step k a b c _ hr ih =>
      cases k₂ with
      | zero => omega
      | succ k₂' => exact PathLe.step (ih (Nat.le_of_succ_le_succ h)) hr

theorem PathLe.trans {α : Type} {r : Rel α} {k₁ k₂ : Nat} {a b c : α}
    (p₁ : PathLe r k₁ a b) (p₂ : PathLe r k₂ b c) : PathLe r (k₁ + k₂) a c := by
  induction p₂ with
  | single hk hr =>
      exact PathLe.mono (by omega) (PathLe.step p₁ hr)
  | @step k b m c _ hr ih =>
      exact PathLe.mono (by omega) (PathLe.step (ih p₁) hr)

theorem brSquarePow_mono {n : Nat} (r : BRel n) (k : Nat) {i j : Fin n}
    (h : (brSquarePow r k).get i j = true) : (brSquarePow r (k + 1)).get i j = true := by
  rw [brSquarePow, BRel.get_memo]
  change toRel (brUnion (brSquarePow r k) (brComp (brSquarePow r k) (brSquarePow r k))) i j
  rw [brUnion_eq]
  exact Or.inl h

theorem brSquarePow_comp {n : Nat} (r : BRel n) (k : Nat) {i m j : Fin n}
    (h₁ : (brSquarePow r k).get i m = true) (h₂ : (brSquarePow r k).get m j = true) :
    (brSquarePow r (k + 1)).get i j = true := by
  rw [brSquarePow, BRel.get_memo]
  change toRel (brUnion (brSquarePow r k) (brComp (brSquarePow r k) (brSquarePow r k))) i j
  rw [brUnion_eq, brComp_eq]
  exact Or.inr ⟨m, h₁, h₂⟩

theorem pathLe_split {α : Type} {r : Rel α} :
    ∀ {k m : Nat} {a b : α}, PathLe r (k + m) a b → 1 ≤ k → 1 ≤ m →
      PathLe r k a b ∨ ∃ c, PathLe r k a c ∧ PathLe r m c b
  | k, 0, _, _, _, _, hm => by omega
  | k, m + 1, a, b, p, hk, _ => by
      cases p with
      | single _ hr => exact Or.inl (PathLe.single hk hr)
      | @step _ _ c _ p' hr =>
          by_cases hm0 : m = 0
          · subst hm0
            exact Or.inr ⟨c, p', PathLe.single (by omega) hr⟩
          · have hm1 : 1 ≤ m := by omega
            rcases pathLe_split p' hk hm1 with hleft | ⟨d, hd1, hd2⟩
            · exact Or.inr ⟨c, hleft, PathLe.single (by omega) hr⟩
            · exact Or.inr ⟨d, hd1, PathLe.step hd2 hr⟩

theorem brSquarePow_of_pathLe {n : Nat} (r : BRel n) :
    ∀ k {i j : Fin n}, PathLe (toRel r) (2 ^ k) i j → (brSquarePow r k).get i j = true
  | 0, i, j, p => by
      cases p with
      | single _ hr => rw [brSquarePow, BRel.get_memo]; exact hr
      | @step k' _ m _ p' hr =>
          cases p' with
          | single hk' _ => omega
  | k + 1, i, j, p => by
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_two]
      rw [hpow] at p
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rcases pathLe_split p hpos hpos with h1 | ⟨m, hm1, hm2⟩
      · exact brSquarePow_mono r k (brSquarePow_of_pathLe r k h1)
      · exact brSquarePow_comp r k (brSquarePow_of_pathLe r k hm1) (brSquarePow_of_pathLe r k hm2)

/-- List-based intermediate vertex chain for pigeonhole shortening on `Fin n`. -/
def IsChain {α : Type} (r : Rel α) : α → List α → α → Prop
  | a, [], b => r a b
  | a, x :: xs, b => r a x ∧ IsChain r x xs b

theorem isChain_of_transGen {α : Type} {r : Rel α} {a b : α} (h : TransGen r a b) :
    ∃ xs, IsChain r a xs b := by
  induction h with
  | single hr => exact ⟨[], hr⟩
  | @tail u v w _ hbc ih =>
      rcases ih with ⟨xs, hxs⟩
      suffices ∀ {p q s : α} (l : List α), IsChain r p l q → r q s → IsChain r p (l ++ [q]) s by
        exact ⟨xs ++ [v], this xs hxs hbc⟩
      intro p q s l
      induction l generalizing p with
      | nil => intro h1 h2; exact ⟨h1, h2⟩
      | cons x l' ihl => intro ⟨h1, h2⟩ h3; exact ⟨h1, ihl h2 h3⟩

theorem pathLe_of_isChain {α : Type} {r : Rel α} :
    ∀ {a b : α} (xs : List α), IsChain r a xs b → PathLe r (xs.length + 1) a b
  | a, b, [], h => PathLe.single (by omega) h
  | a, b, x :: xs, ⟨hax, hrest⟩ => by
      have p1 : PathLe r 1 a x := PathLe.single (by omega) hax
      have p2 : PathLe r (xs.length + 1) x b := pathLe_of_isChain xs hrest
      exact PathLe.mono (by simp; omega) (PathLe.trans p1 p2)

theorem isChain_drop_dup {α : Type} {r : Rel α} {a b : α} {xs : List α}
    (hc : IsChain r a xs b) (x : α) (l₁ l₂ l₃ : List α)
    (heq : xs = l₁ ++ x :: l₂ ++ x :: l₃) :
    IsChain r a (l₁ ++ x :: l₃) b := by
  subst heq
  induction l₁ generalizing a with
  | nil =>
      simp only [List.nil_append] at hc ⊢
      rcases hc with ⟨hax, hrest⟩
      refine ⟨hax, ?_⟩
      clear hax
      suffices ∀ (u : α) (l : List α), IsChain r u (l ++ x :: l₃) b → IsChain r x l₃ b from
        this x l₂ hrest
      intro u l
      induction l generalizing u with
      | nil => intro h; exact h.2
      | cons y l' ih => intro h; exact ih y h.2
  | cons y l₁' ih =>
      simp only [List.cons_append] at hc ⊢
      exact ⟨hc.1, ih hc.2⟩

theorem exists_nodup_chain {α : Type} [DecidableEq α] {r : Rel α} {a b : α}
    (xs : List α) (hc : IsChain r a xs b) :
    ∃ ys, ys.Nodup ∧ IsChain r a ys b := by
  induction hn : xs.length using Nat.strongRecOn generalizing xs with
  | ind m ih =>
      by_cases hnd : xs.Nodup
      · exact ⟨xs, hnd, hc⟩
      · have hdup : ∃ x l₁ l₂ l₃, xs = l₁ ++ x :: l₂ ++ x :: l₃ := by
          clear ih hn hc
          induction xs with
          | nil => exact absurd List.nodup_nil hnd
          | cons y ys ihy =>
              rw [List.nodup_cons] at hnd
              by_cases hmem : y ∈ ys
              · rcases List.append_of_mem hmem with ⟨l₂, l₃, hys⟩
                exact ⟨y, [], l₂, l₃, by simp [hys]⟩
              · have hnd_ys : ¬ ys.Nodup := fun h => hnd ⟨hmem, h⟩
                rcases ihy hnd_ys with ⟨x, l₁, l₂, l₃, hys⟩
                exact ⟨x, y :: l₁, l₂, l₃, by simp [hys]⟩
        rcases hdup with ⟨x, l₁, l₂, l₃, heq⟩
        have hc' := isChain_drop_dup hc x l₁ l₂ l₃ heq
        have hlt : (l₁ ++ x :: l₃).length < m := by
          rw [← hn, heq]
          simp
          omega
        exact ih (l₁ ++ x :: l₃).length hlt (l₁ ++ x :: l₃) hc' rfl

theorem nodup_length_le_of_subset {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {ys zs : List α}, ys.Nodup → (∀ x, x ∈ ys → x ∈ zs) → ys.length ≤ zs.length
  | [], _, _, _ => Nat.zero_le _
  | y :: ys, zs, hnd, hsub => by
      rw [List.nodup_cons] at hnd
      have hy : y ∈ zs := hsub y (by simp)
      have hsub' : ∀ x, x ∈ ys → x ∈ zs.erase y := by
        intro x hx
        have hne : x ≠ y := fun h => hnd.1 (h ▸ hx)
        exact List.mem_erase_of_ne hne |>.mpr (hsub x (by simp [hx]))
      have ih := nodup_length_le_of_subset hnd.2 hsub'
      have hlen : (zs.erase y).length + 1 = zs.length := by
        rw [List.length_erase_of_mem hy]
        have hpos : 0 < zs.length := List.length_pos_of_mem hy
        omega
      simp only [List.length_cons]
      omega

theorem succ_le_two_pow_log2_succ (n : Nat) : n + 1 ≤ 2 ^ (Nat.log2 n + 1) := by
  by_cases h0 : n = 0
  · subst h0; decide
  · have hlt : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
    omega

theorem brPlus_eq {n : Nat} (r : BRel n) :
    toRel (brPlus r) = rPlus (toRel r) := by
  apply toRel_ext
  intro i j
  constructor
  · exact brSquarePow_sound r (Nat.log2 n + 1) i j
  · intro htg
    rcases isChain_of_transGen htg with ⟨xs, hxs⟩
    rcases exists_nodup_chain xs hxs with ⟨ys, hnd, hys⟩
    have hlen : ys.length ≤ n := by
      have h1 := nodup_length_le_of_subset hnd (fun x _ => List.mem_finRange x)
      simpa using h1
    have hpath : PathLe (toRel r) (2 ^ (Nat.log2 n + 1)) i j :=
      PathLe.mono (Nat.le_trans (Nat.succ_le_succ hlen) (succ_le_two_pow_log2_succ n))
        (pathLe_of_isChain ys hys)
    exact brSquarePow_of_pathLe r (Nat.log2 n + 1) hpath

/-! ## Finite concrete candidate execution `FinExec n` -/

structure FinExec (n : Nat) where
  ev : Fin n → Event
  po : BRel n
  rf : BRel n
  co : BRel n
  rmw : BRel n
  amo : BRel n
  lxsx : BRel n
  sm : BRel n
  iicoData : BRel n
  iicoCtrl : BRel n
  iicoOrder : BRel n

namespace FinExec

variable {n : Nat} (ex : FinExec n)

def toCandidateExec : CandidateExec (Fin n) where
  ev := ex.ev
  po := toRel ex.po
  rf := toRel ex.rf
  co := toRel ex.co
  rmw := toRel ex.rmw
  amo := toRel ex.amo
  lxsx := toRel ex.lxsx
  sm := toRel ex.sm
  iicoData := toRel ex.iicoData
  iicoCtrl := toRel ex.iicoCtrl
  iicoOrder := toRel ex.iicoOrder

def bSetOf (p : Event → Bool) : BSet n := BSet.ofFn (fun i => p (ex.ev i))

theorem bSetOf_eq (p : Event → Bool) :
    toESet (ex.bSetOf p) = ex.toCandidateExec.setOf p :=
  toESet_ext (fun i => by simp [bSetOf, BSet.get_ofFn, CandidateExec.setOf, toCandidateExec])

def bR : BSet n := ex.bSetOf Event.isR
def bW : BSet n := ex.bSetOf Event.isW
def bM : BSet n := ex.bSetOf Event.isM
def bExp : BSet n := ex.bSetOf (fun e => e.isExplicit)
def bImp : BSet n := ex.bSetOf (fun e => !e.isExplicit)
def bA : BSet n := ex.bSetOf (fun e => e.isAcquire)
def bQ : BSet n := ex.bSetOf (fun e => e.isAcquirePC)
def bL : BSet n := ex.bSetOf (fun e => e.isRelease)
def bNTRead : BSet n := ex.bSetOf (fun e => e.isR && e.isNTRead)
def bNoRet : BSet n := ex.bSetOf (fun e => e.isNoRet)
def bTag : BSet n := ex.bSetOf (fun e => e.isTag)
def bRreg : BSet n := ex.bSetOf Event.isRreg
def bWreg : BSet n := ex.bSetOf Event.isWreg
def bB : BSet n := ex.bSetOf Event.isB
def bBCC : BSet n := ex.bSetOf (fun e => e.isB && e.isBcc)
def bADDR : BSet n := ex.bSetOf (fun e => e.isAddrSrc)
def bDATA : BSet n := ex.bSetOf (fun e => e.isDataSrc)
def bDMBFull : BSet n := ex.bSetOf Event.isDmbFull
def bDMBLd : BSet n := ex.bSetOf Event.isDmbLd
def bDMBSt : BSet n := ex.bSetOf Event.isDmbSt
def bDSBFull : BSet n := ex.bSetOf Event.isDsbFull
def bDSBLd : BSet n := ex.bSetOf Event.isDsbLd
def bDSBSt : BSet n := ex.bSetOf Event.isDsbSt
def bISB : BSet n := ex.bSetOf Event.isIsb
def bDcCvau : BSet n := ex.bSetOf Event.isDcCvau
def bIc : BSet n := ex.bSetOf Event.isIc
def bExcEntry : BSet n := ex.bSetOf Event.isExcEntry
def bExcRet : BSet n := ex.bSetOf Event.isExcRet
def bSvc : BSet n := ex.bSetOf (fun e => e.isSvc)

def bIntRel : BRel n := BRel.ofFn (fun i j =>
  (ex.ev i).tid.isSome && ((ex.ev i).tid == (ex.ev j).tid))

def bExtRel : BRel n := BRel.ofFn (fun i j => !ex.bIntRel.get i j)

def bLocRel (v : Variant) : BRel n := BRel.ofFn (fun i j =>
  if v.mixed then Event.overlapsLoc (ex.ev i) (ex.ev j)
  else Event.sameExactLoc (ex.ev i) (ex.ev j))

def bSameGpr : BRel n := BRel.ofFn (fun i j =>
  ((ex.ev i).isRreg || (ex.ev i).isWreg) &&
  ((ex.ev j).isRreg || (ex.ev j).isWreg) &&
  (ex.ev i).reg.isSome && ((ex.ev i).reg == (ex.ev j).reg))

def bSameInstance : BRel n := BRel.ofFn (fun i j =>
  ex.bIntRel.get i j && ((ex.ev i).instId == (ex.ev j).instId))

def bFr : BRel n := brComp (brInv ex.rf) ex.co
def bFri : BRel n := brInter ex.bFr ex.bIntRel
def bCoi : BRel n := brInter ex.co ex.bIntRel
def bCa : BRel n := brUnion ex.bFr ex.co
def bScaClass : BRel n :=
  let me := bsInter ex.bM ex.bExp
  brRestrict me ex.sm me

theorem bIntRel_eq : toRel ex.bIntRel = ex.toCandidateExec.intRel :=
  toRel_ext (fun i j => by simp [bIntRel, BRel.get_ofFn, CandidateExec.intRel, toCandidateExec])

theorem bExtRel_eq : toRel ex.bExtRel = ex.toCandidateExec.extRel :=
  toRel_ext (fun i j => by
    simp only [bExtRel, BRel.get_ofFn, CandidateExec.extRel, Bool.not_eq_true']
    rw [← ex.bIntRel_eq]
    simp [toRel])

theorem bLocRel_eq (v : Variant) : toRel (ex.bLocRel v) = ex.toCandidateExec.locRel v :=
  toRel_ext (fun i j => by
    cases hm : v.mixed <;> simp [bLocRel, BRel.get_ofFn, CandidateExec.locRel, toCandidateExec, hm])

theorem bSameGpr_eq : toRel ex.bSameGpr = ex.toCandidateExec.sameGpr :=
  toRel_ext (fun i j => by simp [bSameGpr, BRel.get_ofFn, CandidateExec.sameGpr, toCandidateExec,
      and_assoc])

theorem bSameInstance_eq : toRel ex.bSameInstance = ex.toCandidateExec.sameInstance :=
  toRel_ext (fun i j => by
    simp only [bSameInstance, BRel.get_ofFn, CandidateExec.sameInstance, Bool.and_eq_true,
        beq_iff_eq]
    rw [← ex.bIntRel_eq]
    rfl)

theorem bFr_eq : toRel ex.bFr = ex.toCandidateExec.fr := by
  simp [bFr, CandidateExec.fr, toCandidateExec, brComp_eq, brInv_eq]

theorem bFri_eq : toRel ex.bFri = ex.toCandidateExec.fri := by
  simp [bFri, CandidateExec.fri, brInter_eq, ex.bFr_eq, ex.bIntRel_eq]

theorem bCoi_eq : toRel ex.bCoi = ex.toCandidateExec.coi := by
  simp [bCoi, CandidateExec.coi, toCandidateExec, brInter_eq, ex.bIntRel_eq]

theorem bCa_eq : toRel ex.bCa = ex.toCandidateExec.ca := by
  simp [bCa, CandidateExec.ca, toCandidateExec, brUnion_eq, ex.bFr_eq]

theorem bScaClass_eq : toRel ex.bScaClass = ex.toCandidateExec.scaClass := by
  simp [bScaClass, CandidateExec.scaClass, toCandidateExec, brRestrict_eq, bsInter_eq, bM, bExp,
      bSetOf_eq, CandidateExec.M, CandidateExec.Exp]

end FinExec

/-! ## Computable Boolean mirror of `Cat.Deps`, `Cat.HwReqs`, `Cat.AArch64` -/

namespace Check

variable {n : Nat} (v : Variant) (ex : FinExec n)

def bIicoDataPlus : BRel n := brPlus ex.iicoData
def bIicoCtrlPlus : BRel n := brPlus ex.iicoCtrl
def bIicoOrderPlus : BRel n := brPlus ex.iicoOrder
def bIiAddr : BRel n := brDomRestrict ex.bADDR (bIicoDataPlus ex)
def bIiData : BRel n
    := brDomRestrict ex.bDATA (brPlus (brUnion (bIicoDataPlus ex) (bIicoCtrlPlus ex)))

def bEValidPA : BSet n := bsUnion (bsUnion ex.bM ex.bDcCvau) ex.bIc

def bSameLoc : BRel n :=
  let nonTag := bsDiff (bEValidPA ex) (bsInter ex.bTag ex.bM)
  let tagM := bsInter ex.bTag ex.bM
  brUnion
    (brComp (brDomRestrict nonTag (ex.bLocRel v)) (brIdOn nonTag))
    (brComp (brDomRestrict tagM (ex.bLocRel v)) (brIdOn tagM))

def bScl : BRel n := ex.bLocRel v

def bLrrs : BRel n :=
  let poGpr := brInter ex.po ex.bSameGpr
  brComp (brDomRestrict ex.bWreg (brDiff poGpr (brIntervening ex.bWreg poGpr))) (brIdOn ex.bRreg)

def bLmws : BRel n :=
  let src := bsUnion (bsInter ex.bExp ex.bM) (bsInter (bsInter ex.bImp ex.bTag) ex.bR)
  let dst := bsInter ex.bExp ex.bW
  brComp (brDomRestrict src (brInter ex.po (bSameLoc v ex))) (brIdOn dst)

def bLmrs : BRel n :=
  let poLoc := brInter ex.po (bSameLoc v ex)
  brComp (brDomRestrict ex.bW (brDiff poLoc (brIntervening ex.bW poLoc))) (brIdOn ex.bR)

def bDtrmStep : BRel n :=
  brUnion
    (brUnion
      (brComp (brIdOn (bsCompl (brRan ex.lxsx))) (bLrrs ex))
      (bLmrs v ex))
    (bIicoDataPlus ex)

def bDtrm : BRel n := brPlus (bDtrmStep v ex)

def bDataDep : BRel n :=
  brComp
    (brComp
      (brComp
        (brComp (brIdOn (bsInter ex.bExp ex.bR)) (brInter (bDtrm v ex) ex.po))
        (brIdOn ex.bRreg))
      (brInter (bIicoDataPlus ex) (bIiData ex)))
    (brIdOn (bsInter ex.bExp ex.bW))

def bAddrDstEL0 : BSet n :=
  bsUnion
    (bsUnion (bsInter ex.bExp ex.bM) (bsInter (bsInter ex.bImp ex.bTag) ex.bR))
    (bsUnion ex.bDcCvau ex.bIc)

def bAddrDep : BRel n :=
  brComp
    (brComp
      (brComp
        (brComp (brIdOn (bsInter ex.bExp ex.bR)) (brInter (bDtrm v ex) ex.po))
        (brIdOn ex.bRreg))
      (brInter (bIicoDataPlus ex) (bIiAddr ex)))
    (brIdOn (bAddrDstEL0 ex))

def bCtrlDep : BRel n :=
  brComp
    (brComp
      (brComp
        (brComp
          (brComp (brIdOn (bsInter ex.bExp ex.bR)) (brInter (bDtrm v ex) ex.po))
          (brIdOn ex.bRreg))
        (bIicoDataPlus ex))
      (brIdOn ex.bBCC))
    ex.po

def bPickDtrm : BRel n := brPlus (brUnion (bDtrm v ex) (bIicoCtrlPlus ex))
def bPickBasicDep : BRel n := brComp (brIdOn (bsInter ex.bExp ex.bR)) (bPickDtrm v ex)

def bPickAddrDep : BRel n :=
  brComp
    (brComp
      (brComp
        (brComp (brIdOn (bsInter ex.bExp ex.bR)) (brInter (bPickDtrm v ex) ex.po))
        (brIdOn ex.bRreg))
      (brInter (bIicoDataPlus ex) (bIiAddr ex)))
    (brIdOn (bAddrDstEL0 ex))

def bPickDataDep : BRel n :=
  let iico := brUnion (bIicoDataPlus ex) (brComp (bIicoDataPlus ex) (bIicoCtrlPlus ex))
  brComp
    (brComp
      (brComp
        (brComp (brIdOn (bsInter ex.bExp ex.bR)) (brInter (bPickDtrm v ex) ex.po))
        (brIdOn ex.bRreg))
      (brInter iico (bIiData ex)))
    (brIdOn (bsInter ex.bExp ex.bW))

def bPickCtrlDep : BRel n :=
  brComp
    (brComp
      (brComp
        (brComp
          (brComp (brIdOn (bsInter ex.bExp ex.bR)) (brInter (bPickDtrm v ex) ex.po))
          (brIdOn ex.bRreg))
        (bIicoDataPlus ex))
      (brIdOn ex.bBCC))
    ex.po

def bPickDep : BRel n :=
  brDiff
    (brUnion
      (brUnion (bPickBasicDep v ex) (bPickAddrDep v ex))
      (brUnion (bPickDataDep v ex) (bPickCtrlDep v ex)))
    ex.bSameInstance

def bTcBefore : BRel n :=
  brComp
    (brComp
      (brComp
        (brComp (brIdOn (bsInter (bsInter ex.bImp ex.bTag) ex.bR)) (bIicoDataPlus ex))
        (brIdOn ex.bB))
      (bIicoCtrlPlus ex))
    (brIdOn (bsInter ex.bExp ex.bM))

def bTcIb : BRel n :=
  brComp (bTcBefore ex) (brIdOn (bsCompl (bsInter ex.bExp ex.bR)))

def bExpRNonNoRet : BSet n :=
  let base := bsDiff (bsInter ex.bExp ex.bR) ex.bNoRet
  let tagDom
      := brDom (brComp (brComp (brIdOn (bsInter (bsInter ex.bImp ex.bTag) ex.bR)) ex.bSameInstance)
      (brIdOn base))
  bsUnion base tagDom

def bDsbOb : BRel n :=
  let srcFull := bsUnion (bsUnion ex.bM ex.bDcCvau) ex.bIc
  brUnion
    (brUnion
      (brComp (brComp (brDomRestrict srcFull ex.po) (brIdOn ex.bDSBFull)) ex.po)
      (brComp (brComp (brComp (brIdOn (bExpRNonNoRet ex)) ex.po) (brIdOn ex.bDSBLd)) ex.po))
    (brComp (brComp (brComp (brIdOn (bsInter ex.bExp ex.bW)) ex.po) (brIdOn ex.bDSBSt)) ex.po)

def bIfbSet : BSet n :=
  let excEntryIfb := if !v.exs || v.eis then ex.bExcEntry else bsDiff ex.bExcEntry ex.bSvc
  let excRetIfb := if !v.exs || v.eos then ex.bExcRet else bsEmpty
  bsUnion (bsUnion ex.bISB excEntryIfb) excRetIfb

def bPairs (s : BSet n) : BRel n :=
  BRel.ofFn fun i j => s.get i && s.get j

def bOrderedAddrDep : BRel n :=
  let sc := bsInter ex.bR (ex.bSetOf Event.isScalableRead)
  brRanRestrict (brDiff (bAddrDep v ex) (bPairs sc)) (bsCompl ex.bNTRead)

def bIfbOb : BRel n :=
  let expR := bsInter ex.bExp ex.bR
  let expM := bsInter ex.bExp ex.bM
  let ifbPo := brComp (brIdOn (bIfbSet v ex)) ex.po
  brUnion
    (brUnion
      (brUnion
        (brComp (brDomRestrict expR (bCtrlDep v ex)) ifbPo)
        (brComp (brDomRestrict expR (bPickCtrlDep v ex)) ifbPo))
      (brUnion
        (brComp (brComp (brComp (brDomRestrict expR (bAddrDep v ex)) (brIdOn expM)) ex.po) ifbPo)
        (brComp (brComp (brComp (brDomRestrict expR (bPickAddrDep v ex)) (brIdOn expM)) ex.po)
            ifbPo)))
    (brUnion
      (brUnion
        (brComp (brComp (brDomRestrict expR (bPickAddrDep v ex)) (bTcIb ex)) ifbPo)
        (brComp (bDsbOb ex) ifbPo))
      (brUnion
        (brComp (brComp (brIdOn (bsInter (bsInter ex.bImp ex.bTag) ex.bR)) (bTcIb ex)) ifbPo)
        (brComp (brComp (brComp (brComp (brIdOn (bsInter (bsInter ex.bImp ex.bTag) ex.bR))
            (bTcBefore ex)) (brIdOn expM)) ex.po) ifbPo)))

def bDob : BRel n :=
  let expM := bsInter ex.bExp ex.bM
  let expW := bsInter ex.bExp ex.bW
  let ctrlDst := bsUnion (bsUnion expW ex.bDcCvau) ex.bIc
  let rOrTagR := bsUnion (bsInter ex.bExp ex.bR) (bsInter (bsInter ex.bImp ex.bTag) ex.bR)
  brUnion
    (brUnion
      (brUnion (bOrderedAddrDep v ex) (bDataDep v ex))
      (brUnion
        (brComp (bCtrlDep v ex) (brIdOn ctrlDst))
        (brComp (brComp (brComp (bOrderedAddrDep v ex) (brIdOn expM)) ex.po) (brIdOn expW))))
    (brUnion
      (brUnion
        (brComp (brComp (brComp (bOrderedAddrDep v ex) (brIdOn expM)) (bLmrs v ex)) (brIdOn rOrTagR))
        (brComp (brComp (brComp (bDataDep v ex) (brIdOn expM)) (bLmrs v ex)) (brIdOn rOrTagR)))
      (brComp (brComp (brComp (brComp (brIdOn (bsInter (bsInter ex.bImp ex.bTag) ex.bR)) (bTcBefore
          ex)) (brIdOn expM)) ex.po) (brIdOn expW)))

def bIntrOb : BRel n :=
  let expM := bsInter ex.bExp ex.bM
  brUnion (bTcIb ex) (brComp (brDomRestrict expM (bIicoOrderPlus ex)) (brIdOn expM))

def bPob : BRel n :=
  let expM := bsInter ex.bExp ex.bM
  let expW := bsInter ex.bExp ex.bW
  let dst := bsUnion (bsUnion expW ex.bDcCvau) ex.bIc
  brUnion
    (brUnion
      (brComp (bPickAddrDep v ex) (brIdOn dst))
      (bPickDataDep v ex))
    (brUnion
      (brComp (bPickCtrlDep v ex) (brIdOn dst))
      (brComp (brComp (brComp (bPickAddrDep v ex) (brIdOn expM)) ex.po) (brIdOn expW)))

def bAob : BRel n :=
  let expM := bsInter ex.bExp ex.bM
  let expRAQ
      := bsUnion (bsInter (bsInter ex.bExp ex.bR) ex.bA) (bsInter (bsInter ex.bExp ex.bR) ex.bQ)
  brUnion
    (brComp (brDomRestrict expM ex.rmw) (brIdOn expM))
    (brComp (brComp (brDomRestrict expM ex.rmw) (bLmrs v ex)) (brIdOn expRAQ))

def bBob : BRel n :=
  let expM := bsInter ex.bExp ex.bM
  let expW := bsInter ex.bExp ex.bW
  let expRA := bsInter (bsInter ex.bExp ex.bR) ex.bA
  let expRQ := bsInter (bsInter ex.bExp ex.bR) ex.bQ
  let expWL := bsInter expW ex.bL
  let expMOrTagR := bsUnion expM (bsInter (bsInter ex.bImp ex.bTag) ex.bR)
  let amoRan := brRan (brComp (brDomRestrict expRA ex.amo) (brIdOn expWL))
  brUnion
    (brUnion
      (brUnion
        (brComp (brComp (brComp (brDomRestrict expMOrTagR ex.po) (brIdOn ex.bDMBFull)) ex.po)
            (brIdOn expMOrTagR))
        (brUnion
          (brComp (brComp (brComp (brDomRestrict expM ex.po) (brIdOn ex.bDMBFull)) ex.po) (brIdOn
              ex.bDcCvau))
          (brUnion
            (brComp (brComp (brComp (brDomRestrict ex.bDcCvau ex.po) (brIdOn ex.bDMBFull)) ex.po)
                (brIdOn expM))
            (brComp (brComp (brComp (brDomRestrict ex.bDcCvau ex.po) (brIdOn ex.bDMBFull)) ex.po)
                (brIdOn ex.bDcCvau)))))
      (brUnion
        (brComp (brComp (brComp (brComp (brIdOn (bExpRNonNoRet ex)) ex.po) (brIdOn ex.bDMBLd))
            ex.po) (brIdOn expMOrTagR))
        (brComp (brComp (brComp (brDomRestrict expW ex.po) (brIdOn ex.bDMBSt)) ex.po) (brIdOn
            expW))))
    (brUnion
      (brUnion
        (brComp (brDomRestrict amoRan ex.po) (brIdOn expMOrTagR))
        (brComp (brDomRestrict expWL ex.po) (brIdOn expRA)))
      (brUnion
        (brComp (brComp (brIdOn (bsUnion expRA expRQ)) ex.po) (brIdOn expMOrTagR))
        (brComp (brDomRestrict expMOrTagR ex.po) (brIdOn expWL))))

def bPoSclOb : BRel n :=
  let expM := bsInter ex.bExp ex.bM
  let poScl := brInter ex.po (bScl v ex)
  brUnion
    (brUnion
      (brComp (brDomRestrict expM poScl) (brIdOn ex.bDcCvau))
      (brComp (brDomRestrict ex.bDcCvau poScl) (brIdOn expM)))
    (brComp (brDomRestrict ex.bDcCvau poScl) (brIdOn ex.bDcCvau))

def bLobStep : BRel n :=
  brUnion
    (brUnion
      (brUnion (bIntrOb ex) (bPoSclOb v ex))
      (brUnion (bDsbOb ex) (bIfbOb v ex)))
    (brUnion
      (brUnion
        (brUnion (bLmws v ex) (brComp (bLmws v ex) ex.bScaClass))
        (brUnion (bDob v ex) (bPob v ex)))
      (brUnion (bAob v ex) (bBob ex)))

def bLob : BRel n := brPlus (bLobStep v ex)

def bPickLob : BRel n :=
  brComp (brComp (bPickDep v ex) (bLob v ex)) (brIdOn (bsInter ex.bExp ex.bW))

def bLocalHwReqs : BRel n := brPlus (brUnion (bLob v ex) (bPickLob v ex))

def bExpHazOb : BRel n :=
  let expR := bsInter ex.bExp ex.bR
  -- Deliberate departure from herd, which lacks Arm B2.4.6 YMBMZ.
  -- Neither read in the po pair may carry the hazard exception (including HBBTV).
  let ordinary := bsDiff expR (ex.bSetOf Event.dropsReadHazard)
  let expW := bsInter ex.bExp ex.bW
  let scaOpt := brOpt ex.bScaClass
  brComp
    (brComp
      (brComp
        (brComp
          (brComp
            (brComp
              (brComp
                (brDomRestrict ordinary (brInter ex.po (bSameLoc v ex)))
                (brIdOn ordinary))
              scaOpt)
            (brIdOn expR))
          (brInter ex.bCa ex.bExtRel))
        (brIdOn expW))
      scaOpt)
    -- We take the weak reading of the B2.3.7 note for the final write E2.
    -- The numbered SVE hazard rule names only reads.
    (brIdOn (bsDiff expW (ex.bSetOf Event.dropsWriteHazard)))

def bHwReqs : BRel n := brUnion (bLocalHwReqs v ex) (bExpHazOb v ex)

def bExpObs : BRel n :=
  let expM := bsInter ex.bExp ex.bM
  brUnion
    (brComp (brDomRestrict expM (brInter ex.rf ex.bExtRel)) (brIdOn expM))
    (brComp (brDomRestrict expM (brInter ex.bCa ex.bExtRel)) (brIdOn expM))

def bTagObs : BRel n :=
  let expW := bsInter ex.bExp ex.bW
  let impTagR := bsInter (bsInter ex.bImp ex.bTag) ex.bR
  brUnion
    (brComp (brDomRestrict expW (brInter ex.rf ex.bExtRel)) (brIdOn impTagR))
    (brComp (brDomRestrict impTagR (brInter ex.bCa ex.bExtRel)) (brIdOn expW))

def bObs : BRel n :=
  let scaOpt := brOpt ex.bScaClass
  brUnion (brComp (bExpObs ex) scaOpt) (brComp (bTagObs ex) scaOpt)

def bOb : BRel n := brPlus (brUnion (bHwReqs v ex) (bObs ex))

def bPoRW : BRel n :=
  let poLoc := brInter ex.po (bSameLoc v ex)
  brUnion
    (brUnion
      (brComp (brComp (brIdOn (bsInter ex.bExp ex.bR)) poLoc) (brIdOn (bsInter ex.bExp ex.bW)))
      (brComp (brComp (brIdOn (bsInter ex.bExp ex.bR)) ex.rmw) (brIdOn (bsInter ex.bExp ex.bW))))
    (brComp (brComp (brIdOn (bsInter (bsInter ex.bImp ex.bTag) ex.bR)) poLoc) (brIdOn (bsInter
        (bsInter ex.bExp ex.bTag) ex.bW)))

def bPoWM : BRel n :=
  let poLoc := brInter ex.po (bSameLoc v ex)
  brUnion
    (brUnion
      (brComp (brComp (brIdOn (bsInter ex.bExp ex.bW)) poLoc) (brIdOn (bsInter ex.bExp ex.bR)))
      (brComp (brComp (brIdOn (bsInter (bsInter ex.bExp ex.bTag) ex.bW)) poLoc) (brIdOn (bsInter
          (bsInter ex.bImp ex.bTag) ex.bR))))
    (brComp (brComp (brIdOn (bsInter ex.bExp ex.bW)) poLoc) (brIdOn (bsInter ex.bExp ex.bW)))

def bAtomicViolations : BRel n :=
  let lhs := brInter ex.rmw (brComp ex.bFr ex.co)
  let expRmw := brComp (brDomRestrict ex.bExp ex.rmw) (brIdOn ex.bExp)
  let intBypass := brComp (brComp ex.bFri (brIdOn (bsInter ex.bExp ex.bW))) ex.bCoi
  brDiff lhs (brInter expRmw intBypass)

/-- Computable Boolean consistency checker for `aarch64.cat` EL0 core. -/
def checkConsistent : Bool :=
  brIrrefl (bOb v ex) &&
  brIrrefl (brComp (bPoRW v ex) ex.rf) &&
  brIrrefl (brComp (bPoWM v ex) ex.bCa) &&
  brEmptyRel (bAtomicViolations ex)

attribute [local simp] brComp_eq brIdOn_eq brDomRestrict_eq brRanRestrict_eq brRestrict_eq

/-! ## Soundness and completeness proofs (`Bool` = `Prop`) -/

private theorem bIicoDataPlus_eq
    : toRel (bIicoDataPlus ex) = Cat.iicoDataPlus ex.toCandidateExec := by
  simp [bIicoDataPlus, Cat.iicoDataPlus, FinExec.toCandidateExec, brPlus_eq]

private theorem bIicoCtrlPlus_eq
    : toRel (bIicoCtrlPlus ex) = Cat.iicoCtrlPlus ex.toCandidateExec := by
  simp [bIicoCtrlPlus, Cat.iicoCtrlPlus, FinExec.toCandidateExec, brPlus_eq]

private theorem bIicoOrderPlus_eq
    : toRel (bIicoOrderPlus ex) = Cat.iicoOrderPlus ex.toCandidateExec := by
  simp [bIicoOrderPlus, Cat.iicoOrderPlus, FinExec.toCandidateExec, brPlus_eq]

private theorem bIiAddr_eq : toRel (bIiAddr ex) = Cat.iiAddr ex.toCandidateExec := by
  simp [bIiAddr, Cat.iiAddr,  bIicoDataPlus_eq, FinExec.bADDR, FinExec.bSetOf_eq,
      CandidateExec.ADDR]

private theorem bIiData_eq : toRel (bIiData ex) = Cat.iiData ex.toCandidateExec := by
  simp [bIiData, Cat.iiData,  brPlus_eq, brUnion_eq, bIicoDataPlus_eq, bIicoCtrlPlus_eq,
      FinExec.bDATA, FinExec.bSetOf_eq, CandidateExec.DATA]

private theorem bSameLoc_eq : toRel (bSameLoc v ex) = Cat.sameLoc v ex.toCandidateExec := by
  simp [bSameLoc, Cat.sameLoc, bEValidPA, Cat.eValidPA, brUnion_eq, 
        bsDiff_eq, bsUnion_eq, bsInter_eq, ex.bLocRel_eq,
        FinExec.bM, FinExec.bDcCvau, FinExec.bIc, FinExec.bTag, FinExec.bSetOf_eq,
        CandidateExec.M, CandidateExec.DcCvau, CandidateExec.Ic, CandidateExec.Tag]

private theorem bScl_eq : toRel (bScl v ex) = Cat.scl v ex.toCandidateExec :=
  ex.bLocRel_eq v

private theorem bLrrs_eq : toRel (bLrrs ex) = Cat.lrrs ex.toCandidateExec := by
  simp [bLrrs, Cat.lrrs,  brDiff_eq, brInter_eq, brIntervening_eq, ex.bSameGpr_eq,
        FinExec.bWreg, FinExec.bRreg, FinExec.bSetOf_eq, CandidateExec.Wreg, CandidateExec.Rreg,
            FinExec.toCandidateExec]

private theorem bLmws_eq : toRel (bLmws v ex) = Cat.lmws v ex.toCandidateExec := by
  simp [bLmws, Cat.lmws,  brInter_eq, bsUnion_eq, bsInter_eq, bSameLoc_eq,
        FinExec.bExp, FinExec.bM, FinExec.bImp, FinExec.bTag, FinExec.bR, FinExec.bW,
            FinExec.bSetOf_eq,
        CandidateExec.Exp, CandidateExec.M, CandidateExec.Imp, CandidateExec.Tag, CandidateExec.R,
            CandidateExec.W, FinExec.toCandidateExec]

private theorem bLmrs_eq : toRel (bLmrs v ex) = Cat.lmrs v ex.toCandidateExec := by
  simp [bLmrs, Cat.lmrs,  brDiff_eq, brInter_eq, brIntervening_eq, bSameLoc_eq,
        FinExec.bW, FinExec.bR, FinExec.bSetOf_eq, CandidateExec.W, CandidateExec.R,
            FinExec.toCandidateExec]

private theorem bDtrm_eq : toRel (bDtrm v ex) = Cat.dtrm v ex.toCandidateExec := by
  simp [bDtrm, Cat.dtrm, bDtrmStep, Cat.dtrmStep, brPlus_eq, brUnion_eq, 
        bsCompl_eq, brRan_eq, bLrrs_eq, bLmrs_eq, bIicoDataPlus_eq, FinExec.toCandidateExec]

private theorem bDataDep_eq : toRel (bDataDep v ex) = Cat.dataDep v ex.toCandidateExec := by
  simp [bDataDep, Cat.dataDep,  brInter_eq, bsInter_eq,
        bDtrm_eq, bIicoDataPlus_eq, bIiData_eq,
        FinExec.bExp, FinExec.bR, FinExec.bW, FinExec.bRreg, FinExec.bSetOf_eq,
        CandidateExec.Exp, CandidateExec.R, CandidateExec.W, CandidateExec.Rreg,
            FinExec.toCandidateExec]

private theorem bAddrDstEL0_eq : toESet (bAddrDstEL0 ex) = Cat.addrDstEL0 ex.toCandidateExec := by
  simp [bAddrDstEL0, Cat.addrDstEL0, bsUnion_eq, bsInter_eq,
        FinExec.bExp, FinExec.bM, FinExec.bImp, FinExec.bTag, FinExec.bR, FinExec.bDcCvau,
            FinExec.bIc, FinExec.bSetOf_eq,
        CandidateExec.Exp, CandidateExec.M, CandidateExec.Imp, CandidateExec.Tag, CandidateExec.R,
            CandidateExec.DcCvau, CandidateExec.Ic]

private theorem bAddrDep_eq : toRel (bAddrDep v ex) = Cat.addrDep v ex.toCandidateExec := by
  simp [bAddrDep, Cat.addrDep,  brInter_eq, bsInter_eq,
        bDtrm_eq, bIicoDataPlus_eq, bIiAddr_eq, bAddrDstEL0_eq,
        FinExec.bExp, FinExec.bR, FinExec.bRreg, FinExec.bSetOf_eq,
        CandidateExec.Exp, CandidateExec.R, CandidateExec.Rreg, FinExec.toCandidateExec]

private theorem bCtrlDep_eq : toRel (bCtrlDep v ex) = Cat.ctrlDep v ex.toCandidateExec := by
  simp [bCtrlDep, Cat.ctrlDep,  brInter_eq, bsInter_eq,
        bDtrm_eq, bIicoDataPlus_eq,
        FinExec.bExp, FinExec.bR, FinExec.bRreg, FinExec.bBCC, FinExec.bSetOf_eq,
        CandidateExec.Exp, CandidateExec.R, CandidateExec.Rreg, CandidateExec.BCC,
            FinExec.toCandidateExec]

private theorem bPickDtrm_eq : toRel (bPickDtrm v ex) = Cat.pickDtrm v ex.toCandidateExec := by
  simp [bPickDtrm, Cat.pickDtrm, brPlus_eq, brUnion_eq, bDtrm_eq, bIicoCtrlPlus_eq]

private theorem bPickBasicDep_eq
    : toRel (bPickBasicDep v ex) = Cat.pickBasicDep v ex.toCandidateExec := by
  simp [bPickBasicDep, Cat.pickBasicDep,  bsInter_eq, bPickDtrm_eq,
        FinExec.bExp, FinExec.bR, FinExec.bSetOf_eq, CandidateExec.Exp, CandidateExec.R]

private theorem bPickAddrDep_eq
    : toRel (bPickAddrDep v ex) = Cat.pickAddrDep v ex.toCandidateExec := by
  simp [bPickAddrDep, Cat.pickAddrDep,  brInter_eq, bsInter_eq,
        bPickDtrm_eq, bIicoDataPlus_eq, bIiAddr_eq, bAddrDstEL0_eq,
        FinExec.bExp, FinExec.bR, FinExec.bRreg, FinExec.bSetOf_eq,
        CandidateExec.Exp, CandidateExec.R, CandidateExec.Rreg, FinExec.toCandidateExec]

private theorem bPickDataDep_eq
    : toRel (bPickDataDep v ex) = Cat.pickDataDep v ex.toCandidateExec := by
  simp [bPickDataDep, Cat.pickDataDep,  brInter_eq, brUnion_eq, bsInter_eq,
        bPickDtrm_eq, bIicoDataPlus_eq, bIicoCtrlPlus_eq, bIiData_eq,
        FinExec.bExp, FinExec.bR, FinExec.bW, FinExec.bRreg, FinExec.bSetOf_eq,
        CandidateExec.Exp, CandidateExec.R, CandidateExec.W, CandidateExec.Rreg,
            FinExec.toCandidateExec]

private theorem bPickCtrlDep_eq
    : toRel (bPickCtrlDep v ex) = Cat.pickCtrlDep v ex.toCandidateExec := by
  simp [bPickCtrlDep, Cat.pickCtrlDep,  brInter_eq, bsInter_eq,
        bPickDtrm_eq, bIicoDataPlus_eq,
        FinExec.bExp, FinExec.bR, FinExec.bRreg, FinExec.bBCC, FinExec.bSetOf_eq,
        CandidateExec.Exp, CandidateExec.R, CandidateExec.Rreg, CandidateExec.BCC,
            FinExec.toCandidateExec]

private theorem bPickDep_eq : toRel (bPickDep v ex) = Cat.pickDep v ex.toCandidateExec := by
  simp [bPickDep, Cat.pickDep, brDiff_eq, brUnion_eq, bPickBasicDep_eq, bPickAddrDep_eq,
        bPickDataDep_eq, bPickCtrlDep_eq, ex.bSameInstance_eq]

private theorem bTcBefore_eq : toRel (bTcBefore ex) = Cat.tcBefore ex.toCandidateExec := by
  simp [bTcBefore, Cat.tcBefore,  bsInter_eq, bIicoDataPlus_eq, bIicoCtrlPlus_eq,
        FinExec.bImp, FinExec.bTag, FinExec.bR, FinExec.bB, FinExec.bExp, FinExec.bM,
            FinExec.bSetOf_eq,
        CandidateExec.Imp, CandidateExec.Tag, CandidateExec.R, CandidateExec.B, CandidateExec.Exp,
            CandidateExec.M]

private theorem bTcIb_eq : toRel (bTcIb ex) = Cat.tcIb ex.toCandidateExec := by
  simp [bTcIb, Cat.tcIb,  bsCompl_eq, bsInter_eq, bTcBefore_eq,
        FinExec.bExp, FinExec.bR, FinExec.bSetOf_eq, CandidateExec.Exp, CandidateExec.R]

private theorem bExpRNonNoRet_eq
    : toESet (bExpRNonNoRet ex) = Cat.expRNonNoRet ex.toCandidateExec := by
  simp [bExpRNonNoRet, Cat.expRNonNoRet, bsUnion_eq, bsDiff_eq, bsInter_eq, brDom_eq,
         ex.bSameInstance_eq,
        FinExec.bExp, FinExec.bR, FinExec.bNoRet, FinExec.bImp, FinExec.bTag, FinExec.bSetOf_eq,
        CandidateExec.Exp, CandidateExec.R, CandidateExec.NoRet, CandidateExec.Imp,
            CandidateExec.Tag]

private theorem bDsbOb_eq : toRel (bDsbOb ex) = Cat.dsbOb ex.toCandidateExec := by
  simp [bDsbOb, Cat.dsbOb, brUnion_eq,  bsUnion_eq, bsInter_eq, bExpRNonNoRet_eq,
        FinExec.bM, FinExec.bDcCvau, FinExec.bIc, FinExec.bDSBFull, FinExec.bDSBLd, FinExec.bDSBSt,
        FinExec.bExp, FinExec.bW, FinExec.bSetOf_eq,
        CandidateExec.M, CandidateExec.DcCvau, CandidateExec.Ic, CandidateExec.DSBFull,
            CandidateExec.DSBLd,
        CandidateExec.DSBSt, CandidateExec.Exp, CandidateExec.W, FinExec.toCandidateExec]

private theorem bIfbSet_eq : toESet (bIfbSet v ex) = Cat.ifbSet v ex.toCandidateExec := by
  simp only [bIfbSet, Cat.ifbSet]
  split <;> split <;> simp [bsUnion_eq, bsDiff_eq, bsEmpty_eq,
    FinExec.bISB, FinExec.bExcEntry, FinExec.bExcRet, FinExec.bSvc, FinExec.bSetOf_eq,
    CandidateExec.ISB, CandidateExec.ExcEntry, CandidateExec.ExcRet, CandidateExec.Svc]

private theorem bPairs_eq (s : BSet n) :
    toRel (bPairs s) = rCart (toESet s) (toESet s) :=
  toRel_ext (fun i j => by simp [bPairs, BRel.get_ofFn, rCart, toESet])

private theorem bOrderedAddrDep_eq :
    toRel (bOrderedAddrDep v ex) = Cat.orderedAddrDep v ex.toCandidateExec := by
  simp [bOrderedAddrDep, Cat.orderedAddrDep, brDiff_eq, bPairs_eq, FinExec.bNTRead, CandidateExec.NTRead, bAddrDep_eq, bsCompl_eq, bsInter_eq,
    FinExec.bR, FinExec.bSetOf_eq, CandidateExec.R, FinExec.toCandidateExec]

private theorem bIfbOb_eq : toRel (bIfbOb v ex) = Cat.ifbOb v ex.toCandidateExec := by
  simp [bIfbOb, Cat.ifbOb, brUnion_eq,  bsInter_eq,
        bIfbSet_eq, bCtrlDep_eq, bPickCtrlDep_eq, bAddrDep_eq, bPickAddrDep_eq,
        bTcIb_eq, bDsbOb_eq, bTcBefore_eq,
        FinExec.bExp, FinExec.bR, FinExec.bM, FinExec.bImp, FinExec.bTag, FinExec.bSetOf_eq,
        CandidateExec.Exp, CandidateExec.R, CandidateExec.M, CandidateExec.Imp, CandidateExec.Tag,
            FinExec.toCandidateExec]

private theorem bDob_eq : toRel (bDob v ex) = Cat.dob v ex.toCandidateExec := by
  simp [bDob, Cat.dob, brUnion_eq,  bsUnion_eq, bsInter_eq,
        bOrderedAddrDep_eq, bDataDep_eq, bCtrlDep_eq, bLmrs_eq, bTcBefore_eq,
        FinExec.bExp, FinExec.bM, FinExec.bW, FinExec.bR, FinExec.bDcCvau, FinExec.bIc,
            FinExec.bImp, FinExec.bTag, FinExec.bSetOf_eq,
        CandidateExec.Exp, CandidateExec.M, CandidateExec.W, CandidateExec.R, CandidateExec.DcCvau,
            CandidateExec.Ic, CandidateExec.Imp, CandidateExec.Tag, FinExec.toCandidateExec]

private theorem bIntrOb_eq : toRel (bIntrOb ex) = Cat.intrOb ex.toCandidateExec := by
  simp [bIntrOb, Cat.intrOb, brUnion_eq,  bsInter_eq, bTcIb_eq, bIicoOrderPlus_eq,
        FinExec.bExp, FinExec.bM, FinExec.bSetOf_eq, CandidateExec.Exp, CandidateExec.M]

private theorem bPob_eq : toRel (bPob v ex) = Cat.pob v ex.toCandidateExec := by
  simp [bPob, Cat.pob, brUnion_eq,  bsUnion_eq, bsInter_eq,
        bPickAddrDep_eq, bPickDataDep_eq, bPickCtrlDep_eq,
        FinExec.bExp, FinExec.bM, FinExec.bW, FinExec.bDcCvau, FinExec.bIc, FinExec.bSetOf_eq,
        CandidateExec.Exp, CandidateExec.M, CandidateExec.W, CandidateExec.DcCvau,
            CandidateExec.Ic, FinExec.toCandidateExec]

private theorem bAob_eq : toRel (bAob v ex) = Cat.aob v ex.toCandidateExec := by
  simp [bAob, Cat.aob, brUnion_eq,  bsUnion_eq, bsInter_eq, bLmrs_eq,
        FinExec.bExp, FinExec.bM, FinExec.bR, FinExec.bA, FinExec.bQ, FinExec.bSetOf_eq,
        CandidateExec.Exp, CandidateExec.M, CandidateExec.R, CandidateExec.A, CandidateExec.Q,
            FinExec.toCandidateExec]

private theorem bBob_eq : toRel (bBob ex) = Cat.bob ex.toCandidateExec := by
  simp [bBob, Cat.bob, brUnion_eq,  bsUnion_eq, bsInter_eq,
        brRan_eq, bExpRNonNoRet_eq,
        FinExec.bExp, FinExec.bM, FinExec.bW, FinExec.bR, FinExec.bA, FinExec.bQ, FinExec.bL,
        FinExec.bImp, FinExec.bTag, FinExec.bDcCvau, FinExec.bDMBFull, FinExec.bDMBLd,
            FinExec.bDMBSt, FinExec.bSetOf_eq,
        CandidateExec.Exp, CandidateExec.M, CandidateExec.W, CandidateExec.R, CandidateExec.A,
            CandidateExec.Q, CandidateExec.L,
        CandidateExec.Imp, CandidateExec.Tag, CandidateExec.DcCvau, CandidateExec.DMBFull,
            CandidateExec.DMBLd, CandidateExec.DMBSt, FinExec.toCandidateExec]

private theorem bPoSclOb_eq : toRel (bPoSclOb v ex) = Cat.poSclOb v ex.toCandidateExec := by
  simp [bPoSclOb, Cat.poSclOb, brUnion_eq,  brInter_eq, bsInter_eq, bScl_eq,
        FinExec.bExp, FinExec.bM, FinExec.bDcCvau, FinExec.bSetOf_eq,
        CandidateExec.Exp, CandidateExec.M, CandidateExec.DcCvau, FinExec.toCandidateExec]

private theorem bLob_eq : toRel (bLob v ex) = Cat.lob v ex.toCandidateExec := by
  simp [bLob, Cat.lob, bLobStep, Cat.lobStep, brPlus_eq, brUnion_eq, brComp_eq,
        bIntrOb_eq, bPoSclOb_eq, bDsbOb_eq, bIfbOb_eq, bLmws_eq, ex.bScaClass_eq,
        bDob_eq, bPob_eq, bAob_eq, bBob_eq]

private theorem bLocalHwReqs_eq
    : toRel (bLocalHwReqs v ex) = Cat.localHwReqs v ex.toCandidateExec := by
  simp [bLocalHwReqs, Cat.localHwReqs, bPickLob, Cat.pickLob, brPlus_eq, brUnion_eq, brComp_eq,
        brIdOn_eq, bsInter_eq, bLob_eq, bPickDep_eq,
        FinExec.bExp, FinExec.bW, FinExec.bSetOf_eq, CandidateExec.Exp, CandidateExec.W]

private theorem bExpHazOb_eq : toRel (bExpHazOb v ex) = Cat.expHazOb v ex.toCandidateExec := by
  simp [bExpHazOb, Cat.expHazOb, bsDiff_eq, brInter_eq, brOpt_eq, bsInter_eq,
        bSameLoc_eq, ex.bScaClass_eq, ex.bCa_eq, ex.bExtRel_eq,
        FinExec.bExp, FinExec.bR, FinExec.bW, FinExec.bSetOf_eq,
        CandidateExec.Exp, CandidateExec.R, CandidateExec.W, FinExec.toCandidateExec]

private theorem bHwReqs_eq : toRel (bHwReqs v ex) = Cat.hwReqs v ex.toCandidateExec := by
  simp [bHwReqs, Cat.hwReqs, Cat.hazOb, brUnion_eq, bLocalHwReqs_eq, bExpHazOb_eq]

private theorem bObs_eq : toRel (bObs ex) = Cat.obs ex.toCandidateExec := by
  simp [bObs, Cat.obs, bExpObs, Cat.expObs, bTagObs, Cat.tagObs,
        brUnion_eq,  brInter_eq, brOpt_eq, bsInter_eq,
        ex.bCa_eq, ex.bExtRel_eq, ex.bScaClass_eq,
        FinExec.bExp, FinExec.bM, FinExec.bW, FinExec.bImp, FinExec.bTag, FinExec.bR,
            FinExec.bSetOf_eq,
        CandidateExec.Exp, CandidateExec.M, CandidateExec.W, CandidateExec.Imp, CandidateExec.Tag,
            CandidateExec.R, FinExec.toCandidateExec]

theorem bOb_eq : toRel (bOb v ex) = Cat.ob v ex.toCandidateExec := by
  simp [bOb, Cat.ob, brPlus_eq, brUnion_eq, bHwReqs_eq, bObs_eq]

theorem bPoRW_eq : toRel (bPoRW v ex) = Cat.poRW v ex.toCandidateExec := by
  simp [bPoRW, Cat.poRW, brUnion_eq,  brInter_eq, bsInter_eq, bSameLoc_eq,
        FinExec.bExp, FinExec.bR, FinExec.bW, FinExec.bImp, FinExec.bTag, FinExec.bSetOf_eq,
        CandidateExec.Exp, CandidateExec.R, CandidateExec.W, CandidateExec.Imp, CandidateExec.Tag,
            FinExec.toCandidateExec]

theorem bPoWM_eq : toRel (bPoWM v ex) = Cat.poWM v ex.toCandidateExec := by
  simp [bPoWM, Cat.poWM, brUnion_eq,  brInter_eq, bsInter_eq, bSameLoc_eq,
        FinExec.bExp, FinExec.bR, FinExec.bW, FinExec.bImp, FinExec.bTag, FinExec.bSetOf_eq,
        CandidateExec.Exp, CandidateExec.R, CandidateExec.W, CandidateExec.Imp, CandidateExec.Tag,
            FinExec.toCandidateExec]

theorem bAtomicViolations_eq
    : toRel (bAtomicViolations ex) = Cat.atomicViolations ex.toCandidateExec := by
  simp [bAtomicViolations, Cat.atomicViolations, brDiff_eq, brInter_eq, 
        bsInter_eq, ex.bFr_eq, ex.bFri_eq, ex.bCoi_eq,
        FinExec.bExp, FinExec.bW, FinExec.bSetOf_eq, CandidateExec.Exp, CandidateExec.W,
            FinExec.toCandidateExec]

/-- Exact soundness and completeness of `checkConsistent` w.r.t. `Cat.Consistent`. -/
theorem checkConsistent_iff :
    checkConsistent v ex = true ↔ Cat.Consistent v ex.toCandidateExec := by
  simp only [checkConsistent, Bool.and_eq_true, brIrrefl_iff, brEmptyRel_iff,
             brComp_eq, bOb_eq, bPoRW_eq, bPoWM_eq, ex.bCa_eq, bAtomicViolations_eq,
                 FinExec.toCandidateExec]
  constructor
  · intro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · intro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

/-- Soundness corollary: `checkConsistent v ex = true` implies `Cat.Consistent`. -/
theorem checkConsistent_sound (h : checkConsistent v ex = true) :
    Cat.Consistent v ex.toCandidateExec :=
  (checkConsistent_iff v ex).mp h

/-- Refutation corollary: `checkConsistent v ex = false` implies `¬ Cat.Consistent`. -/
theorem checkConsistent_refute (h : checkConsistent v ex = false) :
    ¬ Cat.Consistent v ex.toCandidateExec := by
  intro hc
  have ht := (checkConsistent_iff v ex).mpr hc
  rw [h] at ht
  contradiction

end Check

end
end IsaWitness.Std.MemModel
