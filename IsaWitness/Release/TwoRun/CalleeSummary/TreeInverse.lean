/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.L6.L3A.TreeDisjoint
public import IsaWitness.Release.Export.KitMem

/-! A page-table inverse for 4 KiB, 48-bit, untagged EL0 trees.
Each table is labeled with its VA prefix. Each valid descriptor extends the
prefix by its nine-bit slot index. At a leaf the label is the virtual page number. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.CalleeSummary.TreeInverse
open IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.ModelIface.Arch.L3A.Tree IsaWitness.ModelIface.Arch.L3A.Chain
set_option autoImplicit false

variable {c : Cfg} {m : PhysMem} {tabs : List (Nat × Nat)} {leaves : List Nat}
variable (L : TreeLayoutData c m tabs leaves) (label : Nat → Nat)
variable (step : ∀ p ∈ tabs, ∀ a, p.2 ≤ a → a < p.2 + 4096 → a % 8 = 0 →
    (readDesc m c.ee a).toNat.testBit 0 = true →
    label (if p.1 < 3 then c.nextTable (readDesc m c.ee a).toNat else
      c.leafBase 3 (readDesc m c.ee a).toNat) = label p.2 * 512 + (a - p.2) / 8)

include L in
private theorem extend {x : BitVec 64} {l p : Nat} (hp : (l,p) ∈ tabs)
    (h : label p = x.toNat / 2 ^ ((4-l)*9+12)) :
    label p * 512 + (c.descAddr l p x - p) / 8 = x.toNat / 2 ^ ((3-l)*9+12) := by
  obtain ⟨hl,ha⟩ := L.tabOk _ hp
  change l ≤ 3 at hl
  simp only [Cfg.descAddr, L.g4, granuleBits, stride, startLevel0 L.g4 L.ia48, L.ia48,
    field, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have he : (if (l == 0) = true then 47 else (3-l)*9+12+9-1) + 1 - ((3-l)*9+12) = 9 := by
    split <;> rename_i h0 <;> simp at h0 <;> omega
  rw [he, or_page ha (by omega), h, show (4-l)*9+12 = (3-l)*9+12 + 9 by omega,
    Nat.pow_add, ← Nat.div_div_eq_div_mul, show 12 - 3 = 9 by rfl]
  omega

include L step in
private theorem path (x : BitVec 64) (fuel l p : Nat) (hp : (l,p) ∈ tabs)
    (h : label p = x.toNat / 2 ^ ((4-l)*9+12)) (t : TablePerms)
    {a : Nat} {d : BitVec 64} {t' : TablePerms}
    (ok : (c.walkFrom m x fuel l p t).2 = .ok (3,a,d,t')) :
    label (c.leafBase 3 d.toNat) = x.toNat / 4096 := by
  induction fuel generalizing l p t with
  | zero => simp [Cfg.walkFrom] at ok
  | succ fuel ih =>
    obtain ⟨hl,ha⟩ := L.tabOk _ hp
    change l ≤ 3 at hl
    obtain ⟨lo,hi,h8⟩ := descAddr_in L.g4 L.ia48 hl ha x
    simp only [Cfg.walkFrom] at ok
    split at ok
    · contradiction
    by_cases valid : (readDesc m c.ee (c.descAddr l p x)).toNat.testBit 0 = true
    · have hs := (step _ hp _ lo hi h8 valid).trans (extend L label hp h)
      by_cases lt : l < 3
      · obtain ⟨bit,next⟩ := L.table _ hp lt _ lo hi h8 valid
        have ne : (l != 3) = true := by simp; omega
        simp only [valid, bit, ne, Bool.not_true, Bool.false_eq_true, ite_false,
          Bool.and_self, ite_true] at ok
        apply ih _ _ next _ _ ok
        simpa only [lt,ite_true,show 4-(l+1) = 3-l by omega] using hs
      · have eq : l = 3 := by omega
        subst l
        simp only [valid, Bool.not_true, Bool.false_eq_true, ite_false, bne_self_eq_false,
          Bool.and_false] at ok
        split at ok <;> try contradiction
        repeat' first | contradiction | split at ok
        cases ok
        exact hs
    · simp [valid] at ok

include L step in
theorem decode [IsaWitness.ModelIface.ModelFacts.ForArch]
    (root : label c.tableBase0 = 0) (notag : c.tbi = false)
    {x : BitVec 64} (lo : x.getLsbD 55 = false)
    {alt : Alt} {pa : Nat} {attrs : Attrs} {ng gp : Bool}
    (ha : alt ∈ (translate c m ⟨false,true,false,true⟩ x).alts)
    (ok : alt.outcome = .ok pa attrs ng gp) :
    x.toNat = label (pa / 4096 * 4096) * 4096 + pa % 4096 := by
  obtain ⟨r,l,a,d,t,good,hw,rfl⟩ := ok_alt_src ha ok
  have low : upperHalf x = false := lo
  have valid : c.vaOutOfRange ⟨false,true,false,true⟩ x = false := by
    simp only [Bool.or_eq_true,not_or] at good
    exact Bool.eq_false_iff.mpr good.1.2
  simp [Cfg.vaOutOfRange, Cfg.addrTop, notag, L.ia48, low, field,
    Nat.shiftRight_eq_div_pow] at valid
  have small : x.toNat < 2^48 := by omega
  obtain ⟨rfl,hs,rfl,h0⟩ := (walk_good L x).2 l a d t (by rw [hw])
  rw [startLevel0 L.g4 L.ia48] at hw
  have h := path L label step x 4 0 _ L.root (root.trans (Nat.div_eq_of_lt small).symm)
    {} (congrArg Prod.snd hw)
  obtain ⟨hp,h52⟩ := leaf_listed L hs h0
  simp only [okAltOf, Outcome.ok.injEq] at ok
  obtain ⟨rfl,-⟩ := ok
  generalize he : c.leafBase 3 (readDesc m c.ee a).toNat = page at hp h ⊢
  have hal := L.leafAligned _ hp
  have ho : c.outputAddr 3 page (readDesc m c.ee a).toNat x =
      ((page >>> 12) <<< 12) ||| (x.toNat % 2^12) := by
    simp [Cfg.outputAddr,Cfg.contiguous,L.g4,granuleBits,stride,isG64,isG16,isG4,h52]
  have hh : (page >>> 12) <<< 12 = page := by
    rw [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]; omega
  rw [ho,hh,or_page hal (Nat.mod_lt _ (by decide)),
    show (page + x.toNat % 2^12) / 4096 * 4096 = page by omega,h]
  omega

open IsaWitness.Release.Export.KitMem

theorem noAlias [IsaWitness.ModelIface.ModelFacts.ForArch]
    (s : State) (tree : ∀ y d, cfgAt s y = some d → TreeLayout d (memOf s) tabs leaves)
    (distinct : ∀ p ∈ tabs, ∀ q ∈ leaves, p.2 ≠ q)
    (inv : ∀ {x : BitVec 64} {pa : Nat} {d : Cfg} {alt : Alt} {attrs : Attrs} {ng gp : Bool},
      x.getLsbD 55 = false → cfgAt s x = some d →
      alt ∈ (translate d (memOf s) ⟨false,true,false,true⟩ x).alts →
      alt.outcome = .ok pa attrs ng gp →
      x.toNat = label (pa / 4096 * 4096) * 4096 + pa % 4096)
    (v : BitVec 64) (n : Nat) (low : ∀ j < n, (v + BitVec.ofNat 64 j).getLsbD 55 = false) :
    WriteNoAlias s v n := by
  have info (x : BitVec 64) (lo : x.getLsbD 55 = false) (pa : Nat)
      (hp : el0ReadPA? s x = some pa) :
      x.toNat = label (pa / 4096 * 4096) * 4096 + pa % 4096 ∧
      ∀ y d acc, cfgAt s y = some d →
        ∀ a ∈ (translate d (memOf s) acc y).reads, ¬ (a ≤ pa ∧ pa < a + 8) := by
    unfold el0ReadPA? at hp
    cases hx : cfgAt s x with
    | none => rw [hx] at hp; cases hp
    | some d =>
      rw [hx] at hp
      change (okResult (translate d (memOf s) ⟨false,true,false,true⟩ x)).bind
        (fun p => some p.1) = some pa at hp
      unfold okResult at hp
      split at hp
      · rename_i p attrs ng gp upd he
        cases hp
        have hm : (⟨.ok p attrs ng gp, upd⟩ : Alt) ∈
            (translate d (memOf s) ⟨false,true,false,true⟩ x).alts :=
          by rw [he]; exact List.mem_singleton_self _
        refine ⟨inv lo hx hm rfl,?_⟩
        intro y c acc hc a ha
        obtain ⟨q,hq,h4,h5⟩ := tree_ok_page (tree x d hx) hm rfl
        obtain ⟨t,ht,h1,h2,h3⟩ := tree_reads (tree y c hc) _ _ a ha
        have T : TreeLayoutData c (memOf s) tabs leaves := tree y c hc
        have := (T.tabOk t ht).2
        have := T.leafAligned q hq
        have := distinct t ht q hq
        omega
      · cases hp
  refine ⟨?_,fun j hj pa hp => (info _ (low j hj) pa hp).2,?_⟩
  · intro x lo j hj pa h1 h2
    exact ⟨j,hj,BitVec.eq_of_toNat_eq
      ((info x lo pa h2).1.trans (info _ (low j hj) pa h1).1.symm)⟩
  · intro x pa lo hp j hj d acc hc a ha i hi he
    exact (info x lo pa hp).2 _ _ _ hc a ha (by omega)

end IsaWitness.Release.TwoRun.CalleeSummary.TreeInverse
