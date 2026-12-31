/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Tools.ReadKind
public import IsaWitness.Std.MemModel.Bridge.Covered.Pred
public noncomputable section
/-!
# Result post-conditions for the Covered generator (D2695)

`Post p Q`: every successful run of `p` returns a value satisfying `Q`. `cv_bind_post` proves
`CoveredLog (p >>= k)` from `CoveredLog p`, `Post p Q` and `CoveredLog (k a)` for the `a` with
`Q a` only, so a fact about a callee's result (an access descriptor's `acctype`) is in context
for the rest of the computation. `post_*`: the closure rules used to prove `Post` of the
`CreateAccDesc*` builders (`Covered/Builders.lean`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.MemModel.Bridge

set_option autoImplicit false

namespace IsaWitness.Std.MemModel.Bridge.Covered

/-- Every successful run of `p` returns a value satisfying `Q`. -/
@[expose] def Post {α : Type} (p : M α) (Q : α → Prop) : Prop :=
  ∀ (s : St) (a : α) (t : St), p s = .ok a t → Q a

theorem post_pure {α : Type} {Q : α → Prop} (a : α) (h : Q a) : Post (pure a : M α) Q := by
  intro s b t e; cases e; exact h

theorem post_throw {α : Type} {Q : α → Prop} (e : Sail.Error ArmFull.exception) :
    Post (EStateM.throw e : M α) Q := by
  intro s b t h; cases h

theorem post_bind {α β : Type} {R : α → Prop} {Q : β → Prop} (p : M α) (k : α → M β)
    (hp : Post p R) (hk : ∀ a, R a → Post (k a) Q) : Post (p >>= k) Q := by
  intro s b t h
  rcases hps : p s with ⟨a, u⟩ | ⟨x, u⟩
  · rw [bind_ok hps] at h; exact hk a (hp s a u hps) u b t h
  · rw [bind_err hps] at h; cases h

theorem post_bind_forget {α β : Type} {Q : β → Prop} (p : M α) (k : α → M β)
    (hk : ∀ a, Post (k a) Q) : Post (p >>= k) Q :=
  post_bind (R := fun _ => True) p k (fun _ _ _ _ => trivial) (fun a _ => hk a)

theorem post_ite {α : Type} {Q : α → Prop} (c : Prop) [Decidable c] (p q : M α)
    (hp : Post p Q) (hq : Post q Q) : Post (if c then p else q) Q := by
  by_cases hc : c
  · rw [if_pos hc]; exact hp
  · rw [if_neg hc]; exact hq

theorem post_dite {α : Type} {Q : α → Prop} (c : Prop) [Decidable c] (p : c → M α)
    (q : ¬ c → M α) (hp : ∀ h, Post (p h) Q) (hq : ∀ h, Post (q h) Q) :
    Post (dite c p q) Q := by
  by_cases hc : c
  · rw [dif_pos hc]; exact hp hc
  · rw [dif_neg hc]; exact hq hc

theorem post_mono {α : Type} {Q R : α → Prop} {p : M α} (hp : Post p Q) (h : ∀ a, Q a → R a) :
    Post p R := fun s a t e => h a (hp s a t e)


/-- `NewAccDesc t` returns a descriptor of type `t`. -/
theorem post_NewAccDesc (t : ArmFull.AccessType) :
    Post (NewAccDesc t : M ArmFull.AccessDescriptor) (fun a => a.acctype = t) := by
  unfold NewAccDesc
  repeat' (first
      | (refine post_bind_forget _ _ ?_; intro _)
      | (refine post_pure _ ?_)
      | (exact post_throw _)
      | split
      | (dsimp only)
      | rfl)

/-- An access descriptor whose valued writes `covb` admits: its kind is classified by `armCls`,
or it is a translation-table, SPE or NV2 access. -/
@[expose] def okDescb (d : ArmFull.AccessDescriptor) : Bool :=
  (Thread.armCls (AccessDescriptor_to_Access_kind d)).isSome || d.acctype == .AccessType_TTW ||
    d.acctype == .AccessType_SPE || d.acctype == .AccessType_NV2

theorem covb_of_okDescb (d : ArmFull.AccessDescriptor) (pa n : Nat) (va : Option Nat) (v : _)
    (tg : _) (h : okDescb d = true) :
    covb (.memWrite pa n va (AccessDescriptor_to_Access_kind d) (some v) tg) = true := by
  rw [IsaWitness.ReadKind.view]
  cases IsaWitness.ReadKind.nt d <;> rcases d with ⟨t⟩ <;> cases t <;>
    first | rfl | exact Bool.noConfusion (show false = true from h)

/-- `okDescb` depends only on the access type. -/
@[expose] def okT : ArmFull.AccessType → Bool
  | .AccessType_IFETCH | .AccessType_IC | .AccessType_DC | .AccessType_AT | .AccessType_GPTW => false
  | _ => true

theorem okDescb_eq (d : ArmFull.AccessDescriptor) : okDescb d = okT d.acctype := by
  unfold okDescb
  rw [IsaWitness.ReadKind.view]
  cases IsaWitness.ReadKind.nt d <;> rcases d with ⟨t⟩ <;> cases t <;> rfl

theorem okDescb_of_acctype (d : ArmFull.AccessDescriptor) (t : ArmFull.AccessType)
    (h : d.acctype = t) (ht : okT t = true) : okDescb d = true := by
  rw [okDescb_eq, h, ht]

theorem okDescb_of_acctype_eq (d d0 : ArmFull.AccessDescriptor) (h : d.acctype = d0.acctype)
    (h0 : okDescb d0 = true) : okDescb d = true := by
  rw [okDescb_eq] at h0 ⊢; rw [h]; exact h0

/-- Rules for `Post` goals of the access-descriptor builders: a bind on `NewAccDesc` keeps its
`acctype`; any other bind is forgotten; conditionals split; the final record has the `acctype`. -/
syntax "post_tac" : tactic
macro_rules
  | `(tactic| post_tac) => `(tactic| (
    repeat' (first
      | (refine post_bind _ _ (post_NewAccDesc _) ?_; intro _ _)
      | (refine post_bind_forget _ _ ?_; intro _)
      | (refine post_pure _ ?_)
      | (exact post_throw _)
      | (exact post_throw _ )
      | split
      | (dsimp only)
      | (simp only [*])
      | rfl)))

/-- `CoveredLog` of a bind whose continuation is needed only at the results `p` can return. -/
theorem cv_bind_post {α β : Type} (p : M α) (k : α → M β) (Q : α → Prop) (hpost : Post p Q)
    (hp : CoveredLog p) (hk : ∀ a, Q a → CoveredLog (k a)) : CoveredLog (p >>= k) := by
  refine ⟨fun s => ?_, fun s e he => ?_⟩
  · obtain ⟨d1, e1, m1⟩ := hp.1 s
    simp only [Bind.bind, EStateM.bind]
    revert e1 m1
    rcases hps : p s with ⟨a, t⟩ | ⟨x, t⟩
    · intro e1 m1
      obtain ⟨d2, e2, m2⟩ := (hk a (hpost s a t hps)).1 t
      refine ⟨d1 ++ d2, ?_, ?_⟩
      · change t.events.toList = _ at e1
        rw [e2, e1, List.append_assoc]
      · change t.mem = _ at m1
        rw [m2, m1, replayWrites_append]
    · intro e1 m1; exact ⟨d1, e1, m1⟩
  · obtain ⟨d1, e1, _⟩ := hp.1 s
    have n1 : newEvents s (p s) = d1 := newEvents_of e1
    rcases hps : p s with ⟨a, t⟩ | ⟨x, t⟩
    · rw [hps] at e1 n1
      change t.events.toList = _ at e1
      have hka := hk a (hpost s a t hps)
      obtain ⟨d2, e2, _⟩ := hka.1 t
      have n2 : newEvents t (k a t) = d2 := newEvents_of e2
      have n12 : newEvents s (k a t) = d1 ++ d2 :=
        newEvents_of (by rw [e2, e1, List.append_assoc])
      rw [bind_ok hps, n12] at he
      rcases List.mem_append.1 he with h | h
      · exact hp.2 s e (by rw [hps, n1]; exact h)
      · exact hka.2 t e (by rw [n2]; exact h)
    · rw [hps] at n1
      have n1' :
          newEvents s (.error x t : EStateM.Result (Sail.Error ArmFull.exception) St β) = d1 := n1
      rw [bind_err hps, n1'] at he
      exact hp.2 s e (by rw [hps, n1]; exact he)

/-- The lifted form (`liftM p >>= f` inside a Sail early-return block). -/
theorem cv_bind_postE {ε α β : Type} (p : M α) (f : α → ExceptT ε M β) (Q : α → Prop)
    (hpost : Post p Q) (hp : CoveredLog p) (hf : ∀ a, Q a → CoveredLog (f a).run) :
    CoveredLog ((liftM p : ExceptT ε M α) >>= f).run := by
  have e : ((liftM p : ExceptT ε M α) >>= f).run = (p >>= fun a => (f a).run) := by
    funext s
    show (ExceptT.bind (ExceptT.lift p) f).run s = _
    simp only [ExceptT.bind, ExceptT.lift, ExceptT.run, ExceptT.mk, ExceptT.bindCont,
      Bind.bind, EStateM.bind, Functor.map, EStateM.map]
    cases p s <;> rfl
  rw [e]
  exact cv_bind_post p (fun a => (f a).run) Q hpost hp hf

/-- `Post` for a Sail early-return block: every normal result satisfies `Q`. -/
@[expose] def PostE {ε α : Type} (x : ExceptT ε M α) (Q : α → Prop) : Prop :=
  Post x.run (fun r => match r with | .ok a => Q a | .error _ => True)

theorem postE_pure {ε α : Type} {Q : α → Prop} (a : α) (h : Q a) :
    PostE (pure a : ExceptT ε M α) Q := by
  intro s r t e; cases e; exact h

theorem postE_bind_forget {ε α β : Type} {Q : β → Prop} (x : ExceptT ε M α)
    (f : α → ExceptT ε M β) (hf : ∀ a, PostE (f a) Q) : PostE (x >>= f) Q := by
  intro s r t h
  change (x.run >>= ExceptT.bindCont f) s = _ at h
  rcases hxs : x.run s with ⟨v, u⟩ | ⟨e, u⟩
  · rw [bind_ok hxs] at h
    cases v with
    | ok a => exact hf a u r t h
    | error e => cases h; trivial
  · rw [bind_err hxs] at h; cases h

theorem postE_bind {ε α β : Type} {R : α → Prop} {Q : β → Prop} (x : ExceptT ε M α)
    (f : α → ExceptT ε M β) (hx : PostE x R) (hf : ∀ a, R a → PostE (f a) Q) :
    PostE (x >>= f) Q := by
  intro s r t h
  change (x.run >>= ExceptT.bindCont f) s = _ at h
  rcases hxs : x.run s with ⟨v, u⟩ | ⟨e, u⟩
  · rw [bind_ok hxs] at h
    cases v with
    | ok a => exact hf a (hx s (.ok a) u hxs) u r t h
    | error e => cases h; trivial
  · rw [bind_err hxs] at h; cases h

theorem postE_ite {ε α : Type} {Q : α → Prop} (c : Prop) [Decidable c] (p q : ExceptT ε M α)
    (hp : PostE p Q) (hq : PostE q Q) : PostE (if c then p else q) Q := by
  by_cases hc : c
  · rw [if_pos hc]; exact hp
  · rw [if_neg hc]; exact hq

theorem post_ite_tau {Q1 Q2 : ArmFull.AccessType} (c : Prop) [Decidable c]
    (p q : M ArmFull.AccessDescriptor) (hp : Post p (fun a => a.acctype = Q1))
    (hq : Post q (fun a => a.acctype = Q2)) :
    Post (if c then p else q) (fun a => a.acctype = if c then Q1 else Q2) := by
  by_cases hc : c
  · rw [if_pos hc]; simpa only [if_pos hc] using hp
  · rw [if_neg hc]; simpa only [if_neg hc] using hq

theorem postE_ite_tau {ε : Type} {Q1 Q2 : ArmFull.AccessType} (c : Prop) [Decidable c]
    (p q : ExceptT ε M ArmFull.AccessDescriptor) (hp : PostE p (fun a => a.acctype = Q1))
    (hq : PostE q (fun a => a.acctype = Q2)) :
    PostE (if c then p else q) (fun a => a.acctype = if c then Q1 else Q2) := by
  by_cases hc : c
  · rw [if_pos hc]; simpa only [if_pos hc] using hp
  · rw [if_neg hc]; simpa only [if_neg hc] using hq

theorem postE_throw {ε α : Type} {Q : α → Prop} (e : ε) : PostE (throw e : ExceptT ε M α) Q := by
  intro s r t h; cases h; trivial

/-- `CoveredLog` of an early-return bind whose continuation is needed only at the normal results
`x` can return. -/
theorem cv_bindE_post {ε α β : Type} (x : ExceptT ε M α) (f : α → ExceptT ε M β) (Q : α → Prop)
    (hpost : PostE x Q) (hx : CoveredLog x.run) (hf : ∀ a, Q a → CoveredLog (f a).run) :
    CoveredLog (x >>= f).run := by
  have e : (x >>= f).run = (x.run >>= ExceptT.bindCont f) := rfl
  rw [e]
  refine cv_bind_post _ _ _ hpost hx ?_
  intro r hr
  cases r with
  | ok a => exact hf a hr
  | error e => exact cv_pure _

end IsaWitness.Std.MemModel.Bridge.Covered
