/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.PacCompute

/-! The published signing method (QARMA3) gives one value for one input, from every state. -/
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace IsaWitness.Std.UserView.Decode.PacSame
set_option autoImplicit false

/-- Two runs from states whose registers satisfy `Q` both finish, keep `Q`, and end in values related by `R`. -/
def Rel (Q : Regs → Prop) {α β : Type} (m : SailM α) (m' : SailM β) (R : α → β → Prop) : Prop :=
  ∀ s s' : State, Q s.regs → Q s'.regs →
    ∃ v u v' u', m s = .ok v u ∧ m' s' = .ok v' u' ∧ Q u.regs ∧ Q u'.regs ∧ R v v'

variable {Q : Regs → Prop}

theorem Rel.pure {α β : Type} {R : α → β → Prop} {v : α} {v' : β} (h : R v v') :
    Rel Q (Pure.pure v : SailM α) (Pure.pure v' : SailM β) R := fun s s' q q' => ⟨v, s, v', s', rfl, rfl, q, q', h⟩
theorem Rel.bind {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} {m : SailM α} {m' : SailM β}
    {f : α → SailM γ} {f' : β → SailM δ} (h : Rel Q m m' R) (k : ∀ v v', R v v' → Rel Q (f v) (f' v') S) :
    Rel Q (m >>= f) (m' >>= f') S := fun s s' q q' => by
  obtain ⟨v, u, v', u', r, r', p, p', e⟩ := h s s' q q'
  obtain ⟨w, x, w', x', t, t', a, a', b⟩ := k v v' e u u' p p'
  exact ⟨w, x, w', x', by simp only [Bind.bind, EStateM.bind, r]; exact t,
    by simp only [Bind.bind, EStateM.bind, r']; exact t', a, a', b⟩
theorem Rel.mono {α β : Type} {R S : α → β → Prop} {m : SailM α} {m' : SailM β} (h : Rel Q m m' R)
    (k : ∀ v v', R v v' → S v v') : Rel Q m m' S := fun s s' q q' => by
  obtain ⟨v, u, v', u', r, r', p, p', e⟩ := h s s' q q'
  exact ⟨v, u, v', u', r, r', p, p', k _ _ e⟩
theorem Rel.draw (n w : Nat) : Rel Q (do let l ← PreSail.occLabel n; undefined_bitvector_at l w)
    (do let l ← PreSail.occLabel n; undefined_bitvector_at l w) (fun _ _ => True) := fun s s' q q' =>
  ⟨_, _, _, _, rfl, rfl, q, q', trivial⟩

/-- A loop keeps a relation that may depend on the index. -/
theorem Rel.loop {α : Type} (range : IntRange) (I : Int → α → α → Prop)
    (body body' : (i : Int) → i ∈ range → α → SailM (ForInStep α))
    (step : ∀ i (hi : i ∈ range) v v', I i v v' → Rel Q (body i hi v) (body' i hi v')
      (fun r r' => ∃ w w', r = .yield w ∧ r' = .yield w' ∧ I (i + range.step) w w'))
    (value : α) (index : Int) (aligned : (index - range.start) % range.step = 0) :
    ∀ value', I index value value' → Rel Q (IntRange.forIn'.loop range body value index aligned)
      (IntRange.forIn'.loop range body' value' index aligned) (fun v v' => ∃ i, i ∉ range ∧ I i v v') := by
  induction value, index, aligned using IntRange.forIn'.loop.induct range with
  | case1 value index aligned member ih =>
    intro value' h
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left member, IntRange.forIn'.loop.eq_1, dite_eq_left member]
    refine Rel.bind (step index member value value' h) fun r r' e => ?_
    obtain ⟨w, w', rfl, rfl, k⟩ := e
    exact ih w w' k
  | case2 value index aligned outside =>
    intro value' h
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right outside, IntRange.forIn'.loop.eq_1, dite_eq_right outside]
    exact Rel.pure ⟨index, outside, h⟩
theorem Rel.forIn {α : Type} (range : IntRange) (I : Int → α → α → Prop) (body body' : Int → α → SailM (ForInStep α))
    (init init' : α) (start : I range.start init init')
    (step : ∀ i, i ∈ range → ∀ v v', I i v v' → Rel Q (body i v) (body' i v')
      (fun r r' => ∃ w w', r = .yield w ∧ r' = .yield w' ∧ I (i + range.step) w w')) :
    Rel Q (forIn range init body) (forIn range init' body') (fun v v' => ∃ i, i ∉ range ∧ I i v v') := by
  change Rel Q (IntRange.forIn' range init fun i _ v => body i v) (IntRange.forIn' range init' fun i _ v => body' i v) _
  unfold IntRange.forIn'
  exact Rel.loop range I _ _ (fun i hi => step i hi) _ _ _ _ start

/-- The bits that `updateSubrange` writes. -/
def block (hi lo : Nat) : BitVec 64 := (BitVec.zeroExtend 64 (BitVec.allOnes (hi - lo + 1))) <<< lo
/-- `a` and `b` have the same bits below the mask `K`. -/
def On (K a b : BitVec 64) : Prop := a &&& K = b &&& K

theorem On.all {a b : BitVec 64} (h : On 0xFFFFFFFFFFFFFFFF#64 a b) : a = b := by
  have e : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64) = BitVec.allOnes 64 := by decide
  unfold On at h; rw [e, BitVec.and_allOnes, BitVec.and_allOnes] at h; exact h
theorem On.weaken {K K' a b : BitVec 64} (h : On K a b) (e : K' = K) : On K' a b := e ▸ h
theorem On.done {K : BitVec 64} (a b : BitVec 64) (h : K = 0#64) : On K a b := by subst h; simp [On]
/-- After writing a block, only the other bits still have to agree. -/
theorem On.upd {K a b : BitVec 64} {hi lo : Nat} {y y' : BitVec (hi - lo + 1)} (e : y = y')
    (h : On (K &&& ~~~ block hi lo) a b) :
    On K (Sail.BitVec.updateSubrange a hi lo y) (Sail.BitVec.updateSubrange b hi lo y') := by
  subst e
  simp only [On, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', block] at h ⊢
  generalize (BitVec.zeroExtend 64 (BitVec.allOnes (hi - lo + 1))) <<< lo = M at h ⊢
  generalize (BitVec.zeroExtend 64 y) <<< lo = Y
  ext i hi
  have t : (a &&& (K &&& ~~~M))[i] = (b &&& (K &&& ~~~M))[i] := by rw [h]
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not] at t ⊢
  revert t
  generalize a[i] = p; generalize b[i] = q; generalize K[i] = k; generalize M[i] = m; generalize Y[i] = n
  revert p q k m n; decide

local macro "all_bits" : tactic => `(tactic| (
  refine On.all ?_
  repeat (refine On.upd rfl ?_)
  exact On.done _ _ (by decide)))

theorem shuffle_rel (x : BitVec 64) : Rel Q (PACCellShuffle x) (PACCellShuffle x) Eq := by
  unfold PACCellShuffle
  exact Rel.bind (Rel.draw 1276 64) fun a b _ => Rel.pure (by all_bits)
theorem invShuffle_rel (x : BitVec 64) : Rel Q (PACCellInvShuffle x) (PACCellInvShuffle x) Eq := by
  unfold PACCellInvShuffle
  exact Rel.bind (Rel.draw 1275 64) fun a b _ => Rel.pure (by all_bits)
theorem four (a b : BitVec 4) (p q r t : BitVec 1) :
    BitVec.update (BitVec.update (BitVec.update (BitVec.update a 3 (Bit p)) 2 (Bit q)) 1 (Bit r)) 0 (Bit t) =
    BitVec.update (BitVec.update (BitVec.update (BitVec.update b 3 (Bit p)) 2 (Bit q)) 1 (Bit r)) 0 (Bit t) := by
  revert a b p q r t; decide +kernel
theorem tweakRot_rel (x : BitVec 4) : Rel Q (TweakCellRot x) (TweakCellRot x) Eq := by
  unfold TweakCellRot
  exact Rel.bind (Rel.draw 1288 4) fun a b _ => Rel.pure (four a b _ _ _ _)
theorem tweakInvRot_rel (x : BitVec 4) : Rel Q (TweakCellInvRot x) (TweakCellInvRot x) Eq := by
  unfold TweakCellInvRot
  exact Rel.bind (Rel.draw 1286 4) fun a b _ => Rel.pure (four a b _ _ _ _)
theorem tweak_rel (x : BitVec 64) : Rel Q (TweakShuffle x) (TweakShuffle x) Eq := by
  unfold TweakShuffle
  refine Rel.bind (Rel.draw 1289 64) fun a b _ => ?_
  repeat (refine Rel.bind (tweakRot_rel _) fun _ _ e => ?_; subst e)
  exact Rel.pure (by all_bits)
theorem tweakInv_rel (x : BitVec 64) : Rel Q (TweakInvShuffle x) (TweakInvShuffle x) Eq := by
  unfold TweakInvShuffle
  refine Rel.bind (Rel.draw 1287 64) fun a b _ => ?_
  repeat (refine Rel.bind (tweakInvRot_rel _) fun _ _ e => ?_; subst e)
  exact Rel.pure (by all_bits)

theorem rot_rel (x : BitVec 4) (n : Nat) : Rel Q (RotCell x n) (RotCell x n) Eq := by
  unfold RotCell
  refine Rel.bind (Rel.draw 1278 8) fun a b _ => Rel.pure ?_
  have e : ∀ (c d y : BitVec 8), Sail.BitVec.updateSubrange c 7 0 y = Sail.BitVec.updateSubrange d 7 0 y := by
    intro c d y
    have m : ~~~ ((BitVec.zeroExtend 8 (BitVec.allOnes (7 - 0 + 1))) <<< 0) = 0#8 := by decide
    simp only [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', m, BitVec.zero_and]
  rw [e a b]

/-- The bits below cell `i`. -/
def low (i : Int) : BitVec 64 := BitVec.ofNat 64 (2 ^ (4 * i.toNat) - 1)

theorem no17 (n : BitVec 4) (h0 : n = 0#4 → False) (h1 : n = 1#4 → False) (h2 : n = 2#4 → False) (h3 : n = 3#4 → False)
    (h4 : n = 4#4 → False) (h5 : n = 5#4 → False) (h6 : n = 6#4 → False) (h7 : n = 7#4 → False) (h8 : n = 8#4 → False)
    (h9 : n = 9#4 → False) (h10 : n = 10#4 → False) (h11 : n = 11#4 → False) (h12 : n = 12#4 → False)
    (h13 : n = 13#4 → False) (h14 : n = 14#4 → False) (h15 : n = 15#4 → False) : False := by
  revert n; decide

theorem sub1_rel (x : BitVec 64) : Rel Q (PACSub1 x) (PACSub1 x) Eq := by
  unfold PACSub1
  refine Rel.bind (Rel.draw 1285 64) fun a b _ => ?_
  refine Rel.bind (R := Eq) ?_ fun v v' e => Rel.pure e
  refine Rel.mono (Rel.forIn _ (fun i v v' => 0 ≤ i ∧ i ≤ 16 ∧ On (low i) v v') _ _ a b
    ⟨by decide, by decide, On.done _ _ (by decide)⟩ ?_) ?_
  · rintro i hi v v' ⟨h0, h1, h⟩
    have hb : i ≤ 15 := by have := hi.1; simp at this; omega
    refine Rel.pure ⟨_, _, rfl, rfl, by show 0 ≤ i + 1; omega, by show i + 1 ≤ 16; omega, ?_⟩
    have cases16 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨
      i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
    clear hi hb h0 h1
    rcases cases16 with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;>
      subst h' <;> dsimp only <;> split <;>
      first
        | (refine On.upd rfl ?_; exact h.weaken (by decide))
        | (exfalso; apply no17 <;> assumption)
  · rintro v v' ⟨i, hi, h0, h1, h⟩
    have e : i = 16 := by
      rcases Int.lt_or_eq_of_le h1 with l | l
      · exact absurd ⟨by simp; omega, by simp⟩ hi
      · exact l
    subst e
    exact h.all

theorem full4 (a b y : BitVec 4) : Sail.BitVec.updateSubrange a 3 0 y = Sail.BitVec.updateSubrange b 3 0 y := by
  have m : ~~~ ((BitVec.zeroExtend 4 (BitVec.allOnes (3 - 0 + 1))) <<< 0) = 0#4 := by decide
  simp only [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', m, BitVec.zero_and]
/-- The bits written in the first `i` columns of the 4 x 4 cells. -/
def cols (i : Int) : BitVec 64 := BitVec.ofNat 64 ((2 ^ (4 * i.toNat) - 1) * 0x0001000100010001)

theorem mult_rel (x : BitVec 64) : Rel Q (PACMult x) (PACMult x) Eq := by
  unfold PACMult
  refine Rel.bind (Rel.draw 1279 4) fun a0 b0 _ => ?_
  refine Rel.bind (Rel.draw 1280 4) fun a1 b1 _ => ?_
  refine Rel.bind (Rel.draw 1281 4) fun a2 b2 _ => ?_
  refine Rel.bind (Rel.draw 1282 4) fun a3 b3 _ => ?_
  refine Rel.bind (Rel.draw 1283 64) fun a b _ => ?_
  refine Rel.bind (R := fun v v' => v.1 = v'.1) ?_ fun v v' e => Rel.pure e
  refine Rel.bind (R := fun v v' => v.1 = v'.1) ?_ fun v v' e => Rel.pure e
  refine Rel.mono (Rel.forIn _ (fun i v v' => 0 ≤ i ∧ i ≤ 4 ∧ On (cols i) v.1 v'.1) _ _ _ _
    ⟨by decide, by decide, On.done _ _ (by decide)⟩ ?_) ?_
  · rintro i hi ⟨v, t0, t1, t2, t3⟩ ⟨v', t0', t1', t2', t3'⟩ ⟨h0, h1, h⟩
    have hb : i ≤ 3 := by have := hi.1; simp at this; omega
    dsimp only at h ⊢
    repeat (refine Rel.bind (rot_rel _ _) fun _ _ e => ?_; subst e)
    refine Rel.pure ⟨_, _, rfl, rfl, by show 0 ≤ i + 1; omega, by show i + 1 ≤ 4; omega, ?_⟩
    have cases4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    clear hi hb h0 h1
    rw [full4 t0 t0', full4 t1 t1', full4 t2 t2', full4 t3 t3']
    rcases cases4 with h' | h' | h' | h' <;> subst h' <;> dsimp only <;>
      (refine On.upd rfl (On.upd rfl (On.upd rfl (On.upd rfl ?_))); exact h.weaken (by decide))
  · rintro v v' ⟨i, hi, h0, h1, h⟩
    have e : i = 4 := by
      rcases Int.lt_or_eq_of_le h1 with l | l
      · exact absurd ⟨by simp; omega, by simp⟩ hi
      · exact l
    subst e
    exact h.all

/-! ## The whole algorithm -/

/-- The three round constants that QARMA3 writes before it reads them. -/
def Good (w : Vector (BitVec 64) 5) : Prop :=
  w[0]! = 0x0000000000000000#64 ∧ w[1]! = 0x13198A2E03707344#64 ∧ w[2]! = 0xA4093822299F31D0#64
def GoodRegs (r : Regs) : Prop := Good (Register.RC.get r)

theorem read_rel : Rel GoodRegs (readReg Register.RC) (readReg Register.RC) (fun w w' => Good w ∧ Good w') :=
  fun s s' q q' => ⟨_, s, _, s', rfl, rfl, q, q', q, q'⟩
theorem good_at {w w' : Vector (BitVec 64) 5} (g : Good w ∧ Good w') {n : Nat} (h : n ≤ 2) : w[n]! = w'[n]! := by
  obtain ⟨⟨a, b, c⟩, a', b', c'⟩ := g
  have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases this with e | e | e <;> subst e
  · exact a.trans a'.symm
  · exact b.trans b'.symm
  · exact c.trans c'.symm
theorem good_writes (w : Vector (BitVec 64) 5) : Good (Sail.vectorUpdate (Sail.vectorUpdate (Sail.vectorUpdate w 0
    0x0000000000000000#64) 1 0x13198A2E03707344#64) 2 0xA4093822299F31D0#64) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Sail.vectorUpdate]

theorem start_rel {β : Type} {f : BitVec 64 → SailM β} (h : ∀ a a', Rel GoodRegs (f a) (f a') Eq) (s s' : State) :
    ∃ v u u',
      ((do let l ← PreSail.occLabel 1290; undefined_bitvector_at l 64) >>= fun a => do
        let w0 ← readReg Register.RC
        writeReg Register.RC (Sail.vectorUpdate w0 0 0x0000000000000000#64)
        let w1 ← readReg Register.RC
        writeReg Register.RC (Sail.vectorUpdate w1 1 0x13198A2E03707344#64)
        let w2 ← readReg Register.RC
        writeReg Register.RC (Sail.vectorUpdate w2 2 0xA4093822299F31D0#64)
        f a) s = .ok v u ∧
      ((do let l ← PreSail.occLabel 1290; undefined_bitvector_at l 64) >>= fun a => do
        let w0 ← readReg Register.RC
        writeReg Register.RC (Sail.vectorUpdate w0 0 0x0000000000000000#64)
        let w1 ← readReg Register.RC
        writeReg Register.RC (Sail.vectorUpdate w1 1 0x13198A2E03707344#64)
        let w2 ← readReg Register.RC
        writeReg Register.RC (Sail.vectorUpdate w2 2 0xA4093822299F31D0#64)
        f a) s' = .ok v u' := by
  let put (s : State) : State := { s with
    regs := Register.RC.set (Sail.vectorUpdate (Sail.vectorUpdate (Sail.vectorUpdate (Register.RC.get s.regs) 0
      0x0000000000000000#64) 1 0x13198A2E03707344#64) 2 0xA4093822299F31D0#64) s.regs }
  have good (s : State) : GoodRegs (put s).regs := good_writes _
  obtain ⟨a, t, a', t', r, r', -, -, -⟩ := Rel.draw (Q := fun _ => True) 1290 64 s s' trivial trivial
  obtain ⟨v, u, v', u', e, e', -, -, rfl⟩ := h a a' (put t) (put t') (good t) (good t')
  refine ⟨v, u, u', ?_, ?_⟩
  · simp only [Bind.bind, EStateM.bind] at r ⊢; rw [r]; exact e
  · simp only [Bind.bind, EStateM.bind] at r' ⊢; rw [r']; exact e'

theorem checked_le {i : Int} (h0 : 0 ≤ i) (h : i ≤ 2) : Sail.Int.toNatChecked i ≤ 2 := by
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with e | e | e <;> subst e <;> decide

/-- **QARMA3 gives one value**: the same from every two states. -/
theorem qarma3_same (data modifier key0 key1 : BitVec 64) (s s' : State) :
    ∃ v u u', ComputePACQARMA data modifier key0 key1 true s = .ok v u ∧
      ComputePACQARMA data modifier key0 key1 true s' = .ok v u' := by
  unfold ComputePACQARMA
  simp only [↓reduceIte, pure_bind]
  refine start_rel (fun a a' => ?_) s s'
  refine Rel.bind (R := fun v v' => v.2 = v'.2) ?_ ?_
  · refine Rel.bind (R := fun v v' => v.2 = v'.2) ?_ fun v v' e => Rel.pure e
    refine Rel.mono (Rel.forIn _ (fun _ v v' => v.2 = v'.2) _ _ _ _ rfl ?_) fun v v' ⟨_, _, e⟩ => e
    rintro i hi ⟨k, m, w⟩ ⟨k', m', w'⟩ e
    cases e
    have b := hi.1; simp at b
    refine Rel.bind read_rel fun r r' g => ?_
    dsimp only
    rw [good_at g (checked_le (by omega) (by omega))]
    refine Rel.bind (R := Eq) ?_ fun _ _ e => ?_
    · split
      · exact Rel.bind (shuffle_rel _) fun _ _ e => e ▸ mult_rel _
      · exact Rel.pure rfl
    subst e
    refine Rel.bind (sub1_rel _) fun _ _ e => ?_; subst e
    refine Rel.bind (tweak_rel _) fun _ _ e => ?_; subst e
    exact Rel.pure ⟨_, _, rfl, rfl, rfl⟩
  rintro ⟨k, m, w⟩ ⟨k', m', w'⟩ e
  cases e
  dsimp only
  refine Rel.bind (shuffle_rel _) fun _ _ e => ?_; subst e
  refine Rel.bind (mult_rel _) fun _ _ e => ?_; subst e
  refine Rel.bind (sub1_rel _) fun _ _ e => ?_; subst e
  refine Rel.bind (shuffle_rel _) fun _ _ e => ?_; subst e
  refine Rel.bind (mult_rel _) fun _ _ e => ?_; subst e
  refine Rel.bind (invShuffle_rel _) fun _ _ e => ?_; subst e
  refine Rel.bind (sub1_rel _) fun _ _ e => ?_; subst e
  refine Rel.bind (mult_rel _) fun _ _ e => ?_; subst e
  refine Rel.bind (invShuffle_rel _) fun _ _ e => ?_; subst e
  refine Rel.bind (R := Eq) ?_ fun _ _ e => e ▸ Rel.pure rfl
  refine Rel.bind (R := Eq) ?_ fun _ _ e => Rel.pure e
  refine Rel.mono (Rel.forIn _ (fun _ v v' => v = v') _ _ _ _ rfl ?_) fun v v' ⟨_, _, e⟩ => e
  rintro i hi ⟨k, m, w⟩ _ rfl
  have b := hi.1; simp at b
  dsimp only
  refine Rel.bind (sub1_rel _) fun _ _ e => ?_; subst e
  refine Rel.bind (R := Eq) ?_ fun _ _ e => ?_
  · split
    · exact Rel.bind (mult_rel _) fun _ _ e => e ▸ invShuffle_rel _
    · exact Rel.pure rfl
  subst e
  refine Rel.bind (tweakInv_rel _) fun _ _ e => ?_; subst e
  refine Rel.bind read_rel fun r r' g => ?_
  have : r[Sail.Int.toNatChecked (2 - i)]! = r'[Sail.Int.toNatChecked (2 - i)]! :=
    good_at g (checked_le (by omega) (by omega))
  exact Rel.pure ⟨_, _, rfl, rfl, by rw [this]⟩
end IsaWitness.Std.UserView.Decode.PacSame
end
