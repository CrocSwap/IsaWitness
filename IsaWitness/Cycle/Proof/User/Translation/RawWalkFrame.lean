/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.S3V2.MemState
public import IsaWitness.Cycle.Interface.UserMemFetch

@[expose] public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Leak IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle.Proof.S3V2Surge
namespace IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false

private theorem field_congr_bits' {x y hi lo : Nat}
    (h : ∀ k, lo ≤ k → k ≤ hi → y.testBit k = x.testBit k) :
    field y hi lo = field x hi lo := by
  unfold field
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  by_cases hk : k < hi + 1 - lo
  · simp only [hk, decide_true, Bool.true_and]; exact h (lo + k) (by omega) (by omega)
  · simp only [hk, decide_false, Bool.false_and]

private theorem granuleBits_ge' (g : TGx) : 12 ≤ granuleBits g := by
  cases g <;> decide

private theorem fo_field {d d' : BitVec 64} (h : FlagsOnly d d') (hi lo : Nat)
    (hk : ∀ k, lo ≤ k → k ≤ hi → k ≠ 7 ∧ k ≠ 10) :
    field d'.toNat hi lo = field d.toNat hi lo :=
  field_congr_bits' fun k h1 h2 => h k (hk k h1 h2).1 (hk k h1 h2).2

private theorem fo_nextTable {c : Translate.Cfg} {d d' : BitVec 64} (h : FlagsOnly d d') :
    c.nextTable d'.toNat = c.nextTable d.toNat := by
  have := granuleBits_ge' c.tgx
  unfold Translate.Cfg.nextTable; dsimp only
  rw [fo_field h 47 (granuleBits c.tgx) (fun k _ _ => by omega),
      fo_field h 15 12 (fun k _ _ => by omega)]

/-- Only bits 0 and 1 and the next table address matter for the walk's read list. -/
theorem rawWalk_reads [IsaWitness.ModelIface.ModelFacts.ForArch]
    [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    (c : Cfg) (m n : PhysMem) (va : BitVec 64)
    (flags : ∀ d, d % 8 = 0 → FlagsOnly (readDesc m c.ee d) (readDesc n c.ee d)) :
    ∀ fuel level base p q, base % 8 = 0 →
      (c.walkFrom n va fuel level base q).1 = (c.walkFrom m va fuel level base p).1 := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ f ih =>
    intro level base p q hb
    simp only [Cfg.walkFrom]
    split
    · rfl
    · have h := flags _ (hAS.descAddr_aligned c level base va hb)
      generalize readDesc m c.ee (c.descAddr level base va) = a at h ⊢
      generalize readDesc n c.ee (c.descAddr level base va) = b at h ⊢
      simp only [h 0 (by decide) (by decide), h 1 (by decide) (by decide), fo_nextTable h]
      split
      · rfl
      · split
        · exact congrArg (_ :: ·) (ih _ _ _ _ (hAS.nextTable_aligned c _))
        · repeat' first | rfl | split

theorem rawWalk_update [IsaWitness.ModelIface.ModelFacts.ForArch]
    [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    {s t : State} {x va : BitVec 64} {c k : Cfg} {ac : Access} {alt : Alt}
    (cx : cfgAt s x = some c) (cv : cfgAt s va = some k)
    (ha : alt ∈ (translate c (memOf s) ac x).alts)
    (mem : t.mem = applyUpdate c.ee s.mem alt.update) :
    (k.walkFrom (memOf t) va 4 k.startLevel k.tableBase0 {}).1 =
      (k.walkFrom (memOf s) va 4 k.startLevel k.tableBase0 {}).1 := by
  apply rawWalk_reads _ _ _ _ _ _ _ _ _ _ (hAS.tableBase0_aligned k)
  intro d hd
  cases hu : alt.update with
  | none =>
    rw [hu] at mem
    have e : memOf t = memOf s := by unfold memOf; rw [mem]; rfl
    rw [e]
    exact fun _ _ _ => rfl
  | some u =>
    obtain ⟨h8, _, old, af, db, _, _, update⟩ :=
      hAS.walkUpdateIsFlags c (memOf s) ac x alt u ha hu
    obtain ⟨_, ee, _⟩ := hAS.cfgAtSharedWalkControls s x va c k cx cv
    have e : memOf t = writeDesc (memOf s) c.ee u.addr u.new := by
      unfold memOf
      rw [mem, hu]
      exact hSP.memOf_applyUpdate c.ee s.mem u
    rw [e, ← ee]
    by_cases eq : d = u.addr
    · subst d
      rw [hAS.readDesc_writeDesc, ← old]
      exact (hAS.leafUpdate_bits _ _ af db u update).1
    · rw [hAS.readDesc_writeDesc_other _ _ _ _ _ h8 hd eq]
      exact fun _ _ _ => rfl

end IsaWitness.Cycle.Proof.User.Translation
