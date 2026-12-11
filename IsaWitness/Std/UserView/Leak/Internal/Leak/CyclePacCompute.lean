/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all ArmFull
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.Arch.Translate.Internal.Draws

/-! Input-oblivious paired execution for `ComputePACQARMA` and `ComputePAC`. -/

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Leak IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000

/-- Two Sail actions are oblivious to their private inputs if, from any `LowEq D`-related
states, any pair of successful runs produces no events and preserves `LowEq D`. -/
def ObliviousPair {α β : Type} (m1 : SailM α) (m2 : SailM β) : Prop :=
  ∀ {D : Nat → Prop} {s1 s2 t1 t2 : State} {a : α} {b : β},
    LowEq D s1 s2 → m1 s1 = .ok a t1 → m2 s2 = .ok b t2 →
    t1.events = s1.events ∧ t2.events = s2.events ∧ LowEq D t1 t2

/-- Strong paired agreement: returns equal values, produces no events, and preserves `LowEq D`. -/
def SyncPair {α : Type} (m : SailM α) : Prop :=
  ∀ {D : Nat → Prop} {s1 s2 t1 t2 : State} {a b : α},
    LowEq D s1 s2 → m s1 = .ok a t1 → m s2 = .ok b t2 →
    a = b ∧ t1.events = s1.events ∧ t2.events = s2.events ∧ LowEq D t1 t2

private def ObliviousStep {α β : Type} (m1 : SailM (ForInStep α)) (m2 : SailM (ForInStep β)) : Prop :=
  ∀ {D : Nat → Prop} {s1 s2 t1 t2 : State} {a : ForInStep α} {b : ForInStep β},
    LowEq D s1 s2 → m1 s1 = .ok a t1 → m2 s2 = .ok b t2 →
    t1.events = s1.events ∧ t2.events = s2.events ∧ LowEq D t1 t2 ∧
    ((∃ x y, a = .yield x ∧ b = .yield y) ∨ (∃ x y, a = .done x ∧ b = .done y))

theorem oblivious_pure {α β : Type} (a : α) (b : β) : ObliviousPair (pure a) (pure b) := by
  intro D s1 s2 t1 t2 _ _ hlow h1 h2
  cases h1; cases h2
  exact ⟨rfl, rfl, hlow⟩

theorem sync_pure {α : Type} (a : α) : SyncPair (pure a) := by
  intro D s1 s2 t1 t2 _ _ hlow h1 h2
  cases h1; cases h2
  exact ⟨rfl, rfl, rfl, hlow⟩

theorem SyncPair.toOblivious {α : Type} {m : SailM α} (h : SyncPair m) : ObliviousPair m m := by
  intro D s1 s2 t1 t2 a b hlow h1 h2
  obtain ⟨_, e1, e2, hl⟩ := h hlow h1 h2
  exact ⟨e1, e2, hl⟩

theorem oblivious_of_noOk {α β : Type} {m1 : SailM α} {m2 : SailM β}
    (h : ∀ s a t, m1 s ≠ .ok a t) : ObliviousPair m1 m2 := by
  intro _ s1 _ t1 _ a _ _ h1 _
  exact (h s1 a t1 h1).elim

theorem oblivious_of_noOk_right {α β : Type} {m1 : SailM α} {m2 : SailM β}
    (h : ∀ s b t, m2 s ≠ .ok b t) : ObliviousPair m1 m2 := by
  intro _ _ s2 _ t2 _ b _ _ h2
  exact (h s2 b t2 h2).elim

theorem oblivious_bind {α β γ δ : Type} {m1 : SailM α} {m2 : SailM β}
    {f1 : α → SailM γ} {f2 : β → SailM δ}
    (hm : ObliviousPair m1 m2) (hf : ∀ a b, ObliviousPair (f1 a) (f2 b)) :
    ObliviousPair (m1 >>= f1) (m2 >>= f2) := by
  intro D s1 s2 t1 t2 c d hlow h1 h2
  simp only [Bind.bind, EStateM.bind] at h1 h2
  cases r1 : m1 s1 with
  | error e u => rw [r1] at h1; cases h1
  | ok a u1 =>
    rw [r1] at h1
    cases r2 : m2 s2 with
    | error e u => rw [r2] at h2; cases h2
    | ok b u2 =>
      rw [r2] at h2
      obtain ⟨e1, e2, hlow'⟩ := hm hlow r1 r2
      obtain ⟨e1', e2', hlow''⟩ := hf a b hlow' h1 h2
      exact ⟨e1'.trans e1, e2'.trans e2, hlow''⟩

theorem sync_bind_oblivious {α β γ : Type} {m : SailM α}
    {f1 : α → SailM β} {f2 : α → SailM γ}
    (hm : SyncPair m) (hf : ∀ a, ObliviousPair (f1 a) (f2 a)) :
    ObliviousPair (m >>= f1) (m >>= f2) := by
  intro D s1 s2 t1 t2 c d hlow h1 h2
  simp only [Bind.bind, EStateM.bind] at h1 h2
  cases r1 : m s1 with
  | error e u => rw [r1] at h1; cases h1
  | ok a u1 =>
    rw [r1] at h1
    cases r2 : m s2 with
    | error e u => rw [r2] at h2; cases h2
    | ok b u2 =>
      rw [r2] at h2
      obtain ⟨rfl, e1, e2, hlow'⟩ := hm hlow r1 r2
      obtain ⟨e1', e2', hlow''⟩ := hf a hlow' h1 h2
      exact ⟨e1'.trans e1, e2'.trans e2, hlow''⟩

theorem sync_bind {α β : Type} {m : SailM α} {f : α → SailM β}
    (hm : SyncPair m) (hf : ∀ a, SyncPair (f a)) : SyncPair (m >>= f) := by
  intro D s1 s2 t1 t2 c d hlow h1 h2
  simp only [Bind.bind, EStateM.bind] at h1 h2
  cases r1 : m s1 with
  | error e u => rw [r1] at h1; cases h1
  | ok a u1 =>
    rw [r1] at h1
    cases r2 : m s2 with
    | error e u => rw [r2] at h2; cases h2
    | ok b u2 =>
      rw [r2] at h2
      obtain ⟨rfl, e1, e2, hlow'⟩ := hm hlow r1 r2
      obtain ⟨eq, e1', e2', hlow''⟩ := hf a hlow' h1 h2
      exact ⟨eq, e1'.trans e1, e2'.trans e2, hlow''⟩

theorem sync_assert (cond : Bool) (msg : String) : SyncPair (ArmFull.assert cond msg) := by
  intro D s1 s2 t1 t2 a b hlow h1 h2
  cases cond
  · simp [ArmFull.assert, PreSail.assert, throw, throwThe, MonadExceptOf.throw, EStateM.throw] at h1
  · simp [ArmFull.assert, PreSail.assert] at h1 h2
    cases h1; cases h2
    exact ⟨rfl, rfl, rfl, hlow⟩

theorem sync_readReg {α : Type} (r : RegisterRef Regs α)
    (heq : ∀ {a b : Regs}, UserContentRegsEq a b → r.get a = r.get b) :
    SyncPair (readReg r) := by
  intro D s1 s2 t1 t2 a b hlow h1 h2
  cases h1; cases h2
  exact ⟨heq hlow.regs, rfl, rfl, hlow⟩

theorem sync_feature (f : Feature) : SyncPair (IsFeatureImplemented f) := by
  intro D s1 s2 t1 t2 a b hlow h1 h2
  simp only [feature_run] at h1 h2
  cases h1; cases h2
  exact ⟨(congrArg (fun r => featureAt r f) hlow.regs).symm, rfl, rfl, hlow⟩

theorem oblivious_ite_left_noOk {α : Type} (c1 c2 : Bool) {m1 m2 : SailM α}
    (h1 : ∀ s a t, m1 s ≠ .ok a t) (h2 : ∀ s a t, m2 s ≠ .ok a t)
    {e1 e2 : SailM α} (he : ObliviousPair e1 e2) :
    ObliviousPair (if c1 then m1 else e1) (if c2 then m2 else e2) := by
  cases c1 <;> cases c2
  · exact he
  · exact oblivious_of_noOk_right h2
  · exact oblivious_of_noOk h1
  · exact oblivious_of_noOk h1

private theorem obliviousStep_yield {α β : Type} (a : α) (b : β) :
    ObliviousStep (pure (.yield a)) (pure (.yield b)) := by
  intro D s1 s2 t1 t2 _ _ hlow h1 h2
  cases h1; cases h2
  exact ⟨rfl, rfl, hlow, Or.inl ⟨a, b, rfl, rfl⟩⟩

private theorem obliviousStep_bind {α β γ δ : Type} {m1 : SailM α} {m2 : SailM β}
    {f1 : α → SailM (ForInStep γ)} {f2 : β → SailM (ForInStep δ)}
    (hm : ObliviousPair m1 m2) (hf : ∀ a b, ObliviousStep (f1 a) (f2 b)) :
    ObliviousStep (m1 >>= f1) (m2 >>= f2) := by
  intro D s1 s2 t1 t2 c d hlow h1 h2
  simp only [Bind.bind, EStateM.bind] at h1 h2
  cases r1 : m1 s1 with
  | error e u => rw [r1] at h1; cases h1
  | ok a u1 =>
    rw [r1] at h1
    cases r2 : m2 s2 with
    | error e u => rw [r2] at h2; cases h2
    | ok b u2 =>
      rw [r2] at h2
      obtain ⟨e1, e2, hlow'⟩ := hm hlow r1 r2
      obtain ⟨e1', e2', hlow'', htag⟩ := hf a b hlow' h1 h2
      exact ⟨e1'.trans e1, e2'.trans e2, hlow'', htag⟩

theorem oblivious_readReg {α : Type} (r : RegisterRef Regs α) :
    ObliviousPair (readReg r) (readReg r) := by
  intro D s1 s2 t1 t2 _ _ hlow h1 h2
  cases h1; cases h2
  exact ⟨rfl, rfl, hlow⟩

private theorem lowEq_bumpState {D : Nat → Prop} {s1 s2 : State} (site : Nat) (hlow : LowEq D s1 s2) :
    LowEq D (bumpState site s1) (bumpState site s2) := by
  refine ⟨hlow.regs, hlow.mem, ?_⟩
  have hr := hlow.rest
  cases s1; cases s2; cases hr
  rfl

theorem oblivious_draw_bits (site width : Nat) :
    ObliviousPair
      (do let l ← PreSail.occLabel site; undefined_bitvector_at l width)
      (do let l ← PreSail.occLabel site; undefined_bitvector_at l width) := by
  intro D s1 s2 t1 t2 _ _ hlow h1 h2
  obtain ⟨v1, r1⟩ : ∃ v, (do let l ← PreSail.occLabel site; undefined_bitvector_at l width) s1 = .ok v (bumpState site s1) := ⟨_, rfl⟩
  obtain ⟨v2, r2⟩ : ∃ v, (do let l ← PreSail.occLabel site; undefined_bitvector_at l width) s2 = .ok v (bumpState site s2) := ⟨_, rfl⟩
  rw [r1] at h1; rw [r2] at h2
  cases h1; cases h2
  exact ⟨rfl, rfl, lowEq_bumpState site hlow⟩

theorem oblivious_draw_bool (site : Nat) :
    ObliviousPair
      (do let l ← PreSail.occLabel site; undefined_bool_at l ())
      (do let l ← PreSail.occLabel site; undefined_bool_at l ()) := by
  intro D s1 s2 t1 t2 _ _ hlow h1 h2
  obtain ⟨v1, r1⟩ : ∃ v, (do let l ← PreSail.occLabel site; undefined_bool_at l ()) s1 = .ok v (bumpState site s1) := ⟨_, rfl⟩
  obtain ⟨v2, r2⟩ : ∃ v, (do let l ← PreSail.occLabel site; undefined_bool_at l ()) s2 = .ok v (bumpState site s2) := ⟨_, rfl⟩
  rw [r1] at h1; rw [r2] at h2
  cases h1; cases h2
  exact ⟨rfl, rfl, lowEq_bumpState site hlow⟩

theorem oblivious_unknown_bits (width : Nat) :
    ObliviousPair (__UNKNOWN_bits width) (__UNKNOWN_bits width) := by
  intro D s1 s2 t1 t2 _ _ hlow h1 h2
  obtain ⟨v1, r1⟩ : ∃ v, __UNKNOWN_bits width s1 = .ok v (bumpState 6 s1) := ⟨_, rfl⟩
  obtain ⟨v2, r2⟩ : ∃ v, __UNKNOWN_bits width s2 = .ok v (bumpState 6 s2) := ⟨_, rfl⟩
  rw [r1] at h1; rw [r2] at h2
  cases h1; cases h2
  exact ⟨rfl, rfl, lowEq_bumpState 6 hlow⟩

private theorem oblivious_forIn_loop {α β : Type} (range : IntRange)
    (b1 : (i : Int) → i ∈ range → α → SailM (ForInStep α))
    (b2 : (i : Int) → i ∈ range → β → SailM (ForInStep β))
    (hb : ∀ i h a b, ObliviousStep (b1 i h a) (b2 i h b))
    (v1 : α) (v2 : β) (idx : Int) (al : (idx - range.start) % range.step = 0) :
    ObliviousPair (IntRange.forIn'.loop range b1 v1 idx al) (IntRange.forIn'.loop range b2 v2 idx al) := by
  induction v1, idx, al using IntRange.forIn'.loop.induct range generalizing v2 with
  | case1 v1 idx al mem ih =>
    intro D s1 s2 t1 t2 out1 out2 hlow h1 h2
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left mem] at h1 h2
    simp only [Bind.bind, EStateM.bind] at h1 h2
    cases step1 : b1 idx mem v1 s1 with
    | error e u => rw [step1] at h1; cases h1
    | ok r1 u1 =>
      rw [step1] at h1
      cases step2 : b2 idx mem v2 s2 with
      | error e u => rw [step2] at h2; cases h2
      | ok r2 u2 =>
        rw [step2] at h2
        obtain ⟨e1, e2, hlow', htag⟩ := hb idx mem v1 v2 hlow step1 step2
        rcases htag with ⟨a', b', rfl, rfl⟩ | ⟨a', b', rfl, rfl⟩
        · obtain ⟨e1', e2', hlow''⟩ := ih a' b' hlow' h1 h2
          exact ⟨e1'.trans e1, e2'.trans e2, hlow''⟩
        · cases h1; cases h2
          exact ⟨e1, e2, hlow'⟩
  | case2 v1 idx al out =>
    intro D s1 s2 t1 t2 out1 out2 hlow h1 h2
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right out] at h1 h2
    cases h1; cases h2
    exact ⟨rfl, rfl, hlow⟩

private theorem oblivious_forIn {α β : Type} (range : IntRange) (init1 : α) (init2 : β)
    (b1 : Int → α → SailM (ForInStep α)) (b2 : Int → β → SailM (ForInStep β))
    (hb : ∀ i a b, ObliviousStep (b1 i a) (b2 i b)) :
    ObliviousPair (forIn range init1 b1) (forIn range init2 b2) := by
  change ObliviousPair (IntRange.forIn' range init1 (fun i _ a => b1 i a)) (IntRange.forIn' range init2 (fun i _ b => b2 i b))
  unfold IntRange.forIn'
  exact oblivious_forIn_loop range _ _ (fun i _ => hb i) init1 init2 range.start (by simp)

private theorem oblivious_rotCell (a b : BitVec 4) (s : Nat) :
    ObliviousPair (RotCell a s) (RotCell b s) := by
  unfold RotCell; exact oblivious_bind (oblivious_draw_bits 1278 8) fun _ _ => oblivious_pure _ _

private theorem oblivious_pacSub1 (a b : BitVec 64) :
    ObliviousPair (PACSub1 a) (PACSub1 b) := by
  unfold PACSub1
  refine oblivious_bind (oblivious_draw_bits 1285 64) fun _ _ => ?_
  refine oblivious_bind ?_ fun _ _ => oblivious_pure _ _
  apply oblivious_forIn
  intro _ _ _; exact obliviousStep_yield _ _

private theorem oblivious_pacSub (a b : BitVec 64) :
    ObliviousPair (PACSub a) (PACSub b) := by
  unfold PACSub
  refine oblivious_bind (oblivious_draw_bits 1284 64) fun _ _ => ?_
  refine oblivious_bind ?_ fun _ _ => oblivious_pure _ _
  apply oblivious_forIn
  intro _ _ _; exact obliviousStep_yield _ _

private theorem oblivious_pacInvSub (a b : BitVec 64) :
    ObliviousPair (PACInvSub a) (PACInvSub b) := by
  unfold PACInvSub
  refine oblivious_bind (oblivious_draw_bits 1277 64) fun _ _ => ?_
  refine oblivious_bind ?_ fun _ _ => oblivious_pure _ _
  apply oblivious_forIn
  intro _ _ _; exact obliviousStep_yield _ _

private theorem oblivious_shuffle (a b : BitVec 64) :
    ObliviousPair (PACCellShuffle a) (PACCellShuffle b) := by
  unfold PACCellShuffle
  exact oblivious_bind (oblivious_draw_bits 1276 64) fun _ _ => oblivious_pure _ _

private theorem oblivious_invShuffle (a b : BitVec 64) :
    ObliviousPair (PACCellInvShuffle a) (PACCellInvShuffle b) := by
  unfold PACCellInvShuffle
  exact oblivious_bind (oblivious_draw_bits 1275 64) fun _ _ => oblivious_pure _ _

private theorem oblivious_mult (a b : BitVec 64) :
    ObliviousPair (PACMult a) (PACMult b) := by
  unfold PACMult
  refine oblivious_bind (oblivious_draw_bits 1279 4) fun _ _ => ?_
  refine oblivious_bind (oblivious_draw_bits 1280 4) fun _ _ => ?_
  refine oblivious_bind (oblivious_draw_bits 1281 4) fun _ _ => ?_
  refine oblivious_bind (oblivious_draw_bits 1282 4) fun _ _ => ?_
  refine oblivious_bind (oblivious_draw_bits 1283 64) fun _ _ => ?_
  refine oblivious_bind ?_ fun _ _ => oblivious_pure _ _
  refine oblivious_bind ?_ fun _ _ => oblivious_pure _ _
  apply oblivious_forIn
  intro _ acc1 acc2
  obtain ⟨o1, r0, r1, r2, r3⟩ := acc1
  obtain ⟨o2, s0, s1, s2, s3⟩ := acc2
  repeat (refine obliviousStep_bind (oblivious_rotCell _ _ _) fun _ _ => ?_)
  exact obliviousStep_yield _ _

private theorem oblivious_tweakCellRot (a b : BitVec 4) :
    ObliviousPair (TweakCellRot a) (TweakCellRot b) := by
  unfold TweakCellRot
  exact oblivious_bind (oblivious_draw_bits 1288 4) fun _ _ => oblivious_pure _ _

private theorem oblivious_tweakCellInvRot (a b : BitVec 4) :
    ObliviousPair (TweakCellInvRot a) (TweakCellInvRot b) := by
  unfold TweakCellInvRot
  exact oblivious_bind (oblivious_draw_bits 1286 4) fun _ _ => oblivious_pure _ _

private theorem oblivious_tweakShuffle (a b : BitVec 64) :
    ObliviousPair (TweakShuffle a) (TweakShuffle b) := by
  unfold TweakShuffle
  refine oblivious_bind (oblivious_draw_bits 1289 64) fun _ _ => ?_
  repeat (refine oblivious_bind (oblivious_tweakCellRot _ _) fun _ _ => ?_)
  exact oblivious_pure _ _

private theorem oblivious_tweakInvShuffle (a b : BitVec 64) :
    ObliviousPair (TweakInvShuffle a) (TweakInvShuffle b) := by
  unfold TweakInvShuffle
  refine oblivious_bind (oblivious_draw_bits 1287 64) fun _ _ => ?_
  repeat (refine oblivious_bind (oblivious_tweakCellInvRot _ _) fun _ _ => ?_)
  exact oblivious_pure _ _

private theorem oblivious_bind_writeRC {γ δ : Type} (idx : Nat) (val : BitVec 64)
    {f1 : Unit → SailM γ} {f2 : Unit → SailM δ}
    (hf : ObliviousPair (f1 ()) (f2 ())) :
    ObliviousPair
      (readReg Register.RC >>= fun w => writeReg Register.RC (vectorUpdate w idx val) >>= f1)
      (readReg Register.RC >>= fun w => writeReg Register.RC (vectorUpdate w idx val) >>= f2) := by
  intro D s1 s2 t1 t2 c d hlow h1 h2
  simp only [Bind.bind, EStateM.bind, PreSail.readReg_apply, PreSail.writeReg_apply] at h1 h2
  have hrc : s1.regs.RC = s2.regs.RC := (congrArg Register.RC.get hlow.regs).symm
  have hlow' : LowEq D
      {s1 with regs := Register.RC.set (vectorUpdate s1.regs.RC idx val) s1.regs}
      {s2 with regs := Register.RC.set (vectorUpdate s2.regs.RC idx val) s2.regs} := by
    refine ⟨?_, hlow.mem, ?_⟩
    · change UserContentRegsEq (Register.RC.set (vectorUpdate s1.regs.RC idx val) s1.regs)
        (Register.RC.set (vectorUpdate s2.regs.RC idx val) s2.regs)
      rw [hrc]
      exact congrArg (Register.RC.set (vectorUpdate s2.regs.RC idx val)) hlow.regs
    · exact congrArg (fun u => {u with regs := Register.RC.set (vectorUpdate s2.regs.RC idx val) s2.regs}) hlow.rest
  have res := hf hlow' h1 h2
  exact res

theorem computePACQARMA_oblivious (d1 d2 m1 m2 k0 k1 : BitVec 64) (isq3 : Bool) :
    ObliviousPair (ComputePACQARMA d1 m1 k0 k1 isq3) (ComputePACQARMA d2 m2 k0 k1 isq3) := by
  unfold ComputePACQARMA
  refine oblivious_bind (oblivious_draw_bits 1290 64) fun _ _ => ?_
  refine oblivious_bind_writeRC 0 _ ?_
  refine oblivious_bind_writeRC 1 _ ?_
  refine oblivious_bind_writeRC 2 _ ?_
  cases isq3
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
  · refine oblivious_bind_writeRC 3 _ ?_
    refine oblivious_bind_writeRC 4 _ ?_
    refine oblivious_bind ?_ fun first1 first2 => ?_
    · apply oblivious_forIn
      intro i acc1 acc2
      obtain ⟨rk1, rm1, wv1⟩ := acc1
      obtain ⟨rk2, rm2, wv2⟩ := acc2
      refine obliviousStep_bind (oblivious_readReg Register.RC) fun _ _ => ?_
      refine obliviousStep_bind ?_ fun _ _ => ?_
      · split
        · exact oblivious_bind (oblivious_shuffle _ _) fun _ _ => oblivious_mult _ _
        · exact oblivious_pure _ _
      refine obliviousStep_bind (oblivious_pacSub _ _) fun _ _ => ?_
      refine obliviousStep_bind (oblivious_tweakShuffle _ _) fun _ _ => obliviousStep_yield _ _
    · obtain ⟨rk1, rm1, wv1⟩ := first1
      obtain ⟨rk2, rm2, wv2⟩ := first2
      refine oblivious_bind (oblivious_shuffle _ _) fun _ _ => ?_
      refine oblivious_bind (oblivious_mult _ _) fun _ _ => ?_
      refine oblivious_bind (oblivious_pacSub _ _) fun _ _ => ?_
      refine oblivious_bind (oblivious_shuffle _ _) fun _ _ => ?_
      refine oblivious_bind (oblivious_mult _ _) fun _ _ => ?_
      refine oblivious_bind (oblivious_invShuffle _ _) fun _ _ => ?_
      refine oblivious_bind (oblivious_pacInvSub _ _) fun _ _ => ?_
      refine oblivious_bind (oblivious_mult _ _) fun _ _ => ?_
      refine oblivious_bind (oblivious_invShuffle _ _) fun _ _ => ?_
      refine oblivious_bind ?_ fun _ _ => oblivious_pure _ _
      apply oblivious_forIn
      intro i acc1 acc2
      obtain ⟨rk1, rm1, wv1⟩ := acc1
      obtain ⟨rk2, rm2, wv2⟩ := acc2
      refine obliviousStep_bind (oblivious_pacInvSub _ _) fun _ _ => ?_
      refine obliviousStep_bind ?_ fun _ _ => ?_
      · split
        · exact oblivious_bind (oblivious_mult _ _) fun _ _ => oblivious_invShuffle _ _
        · exact oblivious_pure _ _
      refine obliviousStep_bind (oblivious_tweakInvShuffle _ _) fun _ _ => ?_
      refine obliviousStep_bind (oblivious_readReg Register.RC) fun _ _ => obliviousStep_yield _ _
  · refine oblivious_bind ?_ fun first1 first2 => ?_
    · apply oblivious_forIn
      intro i acc1 acc2
      obtain ⟨rk1, rm1, wv1⟩ := acc1
      obtain ⟨rk2, rm2, wv2⟩ := acc2
      refine obliviousStep_bind (oblivious_readReg Register.RC) fun _ _ => ?_
      refine obliviousStep_bind ?_ fun _ _ => ?_
      · split
        · exact oblivious_bind (oblivious_shuffle _ _) fun _ _ => oblivious_mult _ _
        · exact oblivious_pure _ _
      refine obliviousStep_bind (oblivious_pacSub1 _ _) fun _ _ => ?_
      refine obliviousStep_bind (oblivious_tweakShuffle _ _) fun _ _ => obliviousStep_yield _ _
    · obtain ⟨rk1, rm1, wv1⟩ := first1
      obtain ⟨rk2, rm2, wv2⟩ := first2
      refine oblivious_bind (oblivious_shuffle _ _) fun _ _ => ?_
      refine oblivious_bind (oblivious_mult _ _) fun _ _ => ?_
      refine oblivious_bind (oblivious_pacSub1 _ _) fun _ _ => ?_
      refine oblivious_bind (oblivious_shuffle _ _) fun _ _ => ?_
      refine oblivious_bind (oblivious_mult _ _) fun _ _ => ?_
      refine oblivious_bind (oblivious_invShuffle _ _) fun _ _ => ?_
      refine oblivious_bind (oblivious_pacSub1 _ _) fun _ _ => ?_
      refine oblivious_bind (oblivious_mult _ _) fun _ _ => ?_
      refine oblivious_bind (oblivious_invShuffle _ _) fun _ _ => ?_
      refine oblivious_bind ?_ fun _ _ => oblivious_pure _ _
      apply oblivious_forIn
      intro i acc1 acc2
      obtain ⟨rk1, rm1, wv1⟩ := acc1
      obtain ⟨rk2, rm2, wv2⟩ := acc2
      refine obliviousStep_bind (oblivious_pacSub1 _ _) fun _ _ => ?_
      refine obliviousStep_bind ?_ fun _ _ => ?_
      · split
        · exact oblivious_bind (oblivious_mult _ _) fun _ _ => oblivious_invShuffle _ _
        · exact oblivious_pure _ _
      refine obliviousStep_bind (oblivious_tweakInvShuffle _ _) fun _ _ => ?_
      refine obliviousStep_bind (oblivious_readReg Register.RC) fun _ _ => obliviousStep_yield _ _

theorem computePAC_oblivious (d1 d2 m1 m2 k0 k1 : BitVec 64) (isgeneric : Bool) :
    ObliviousPair (ComputePAC d1 m1 k0 k1 isgeneric) (ComputePAC d2 m2 k0 k1 isgeneric) := by
  unfold ComputePAC
  have hImp : SyncPair (UsePACIMP isgeneric) := by
    cases isgeneric <;> simp only [UsePACIMP, HavePACIMPGeneric, HavePACIMPAuth, Bool.false_eq_true, ↓reduceIte] <;> exact sync_feature _
  have hQ3 : SyncPair (UsePACQARMA3 isgeneric) := by
    cases isgeneric <;> simp only [UsePACQARMA3, HavePACQARMA3Generic, HavePACQARMA3Auth, Bool.false_eq_true, ↓reduceIte] <;> exact sync_feature _
  have hQ5 : SyncPair (UsePACQARMA5 isgeneric) := by
    cases isgeneric <;> simp only [UsePACQARMA5, HavePACQARMA5Generic, HavePACQARMA5Auth, Bool.false_eq_true, ↓reduceIte] <;> exact sync_feature _
  apply sync_bind_oblivious hImp; intro useImp
  cases useImp
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply sync_bind_oblivious hQ3; intro useQ3
    cases useQ3
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply sync_bind_oblivious hQ5; intro useQ5
      cases useQ5
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact oblivious_draw_bits 1291 64
      · simp only [↓reduceIte]
        exact computePACQARMA_oblivious d1 d2 m1 m2 k0 k1 false
    · simp only [↓reduceIte]
      exact computePACQARMA_oblivious d1 d2 m1 m2 k0 k1 true
  · simp only [↓reduceIte]
    unfold ComputePACIMPDEF
    exact oblivious_unknown_bits 64

end IsaWitness.Std.Leak
end
