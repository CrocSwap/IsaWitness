/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleExplicitV2
public import IsaWitness.ModelIface.Step.ProjStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleSkeleton
public import IsaWitness.ModelIface.Step.Shims

/-!
# `CallEventsV1`, the lift through a program run (D222, L6 plan row 25)

The real observation of a cycle is the byte set of its explicit data events
(`traceBytes (dataVATraceV2 (eventDelta s t))`; `traceBytes` is CertiFFI's `realBytes`, `accBytes` its `imBytes`,
both over `Bool × Option Nat`). This module lifts a per-call fact to a whole program run:

* `accLog H A p s`: the accesses `A` of the calls a run of `p` under handler `H` makes, in order. It
    has
  the same recursion as `Prog.runWith` (and as CertiFFI's `callLog`); a call whose handler fails
      still contributes
  its accesses.
* `CallBytes A c s`: one call's events, against its accesses. On `.ok` the events only append, and
    their bytes are
  exactly the accesses' bytes (as sets). On an error they are a subset: a fault on a later page
      comes after an
  earlier page's events.
* `CallsBytes A p s`: `CallBytes` holds at every call the real run reaches, and every draw it
    reaches is safe.
* `prog_callBytes`: then the whole run's bytes are the log's bytes
    (`.ok`: equal sets; error: a subset).

The per-call facts for the memory call kinds are separate
    (they depend on the decisions about atomics, DC ZVA and
the memory type).
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Leak
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false

@[expose] public section

/-- A byte of an observation: write flag and address (`none`: an access without a virtual address).
    -/
abbrev VByte := Bool × Option Nat

/-- The bytes of a real data-access trace `(va?, size, isWrite)` (CertiFFI's `realBytes`). -/
def traceBytes (tr : List (Option Nat × Nat × Bool)) : List VByte :=
  tr.flatMap fun a => match a.1 with
    | some v => (List.range a.2.1).map fun i => (a.2.2, some ((v + i) % 2 ^ 64))
    | none => [(a.2.2, none)]

/-- The bytes of an access list `(isWrite, va, len)` (CertiFFI's `imBytes`). -/
def accBytes (accs : List (Bool × BitVec 64 × Nat)) : List VByte :=
  accs.flatMap fun a => (List.range a.2.2).map fun i => (a.1, some
                                                         (a.2.1 + BitVec.ofNat 64 i).toNat)

/-- The bytes of the explicit data events from `s` to `t`. -/
def runBytes (s t : State) : List VByte := traceBytes (dataVATraceV2 (eventDelta s t))

/-- The accesses of one call, from the registers when it is made. -/
abbrev AccFn := ∀ {α : Type}, Regs → Call α → List (Bool × BitVec 64 × Nat)

/-- The accesses of the calls a run of `p` under `H` makes, in order (the recursion of
    `Prog.runWith`). -/
noncomputable def accLog (H : Handler) (A : AccFn) : Prog → State → List (Bool × BitVec 64 × Nat)
  | .done, _ => []
  | .setRegs g _ _ k, s => accLog H A k { s with regs := g s s.regs }
  | .bump site k, s => accLog H A k (bumpState site s)
  | .skip ks k, s => accLog H A k (skipState (ks s.regs) s)
  | .peek f k, s => accLog H A (k (f s.regs)) s
  | .choose site u k, s =>
    match u.run (nextLabel site s) (bumpState site s) with
    | .ok v s' => accLog H A (k v) s'
    | .error _ _ => []
  | .test c t e, s => if c s then accLog H A t s else accLog H A e s
  | .call c k, s =>
    A s.regs (c s) ++ match H (c s) s with
      | .ok v s' => accLog H A (k v) s'
      | .error _ _ => []
  | .raise _, _ => []

/-- One call's events against its accesses: on `.ok`, appended events with exactly the accesses' bytes; on an
error, appended events with a subset of them. -/
def CallBytes (A : AccFn) {α : Type} (c : Call α) (s : State) : Prop :=
  (∀ v t, c.run s = .ok v t → EventsPrefix s t ∧ ∀ b, b ∈ runBytes s t ↔ b ∈ accBytes (A s.regs c))
      ∧
  (∀ e t, c.run s = .error e t → EventsPrefix s t ∧ ∀ b, b ∈ runBytes s t → b ∈ accBytes
   (A s.regs c))

/-- `CallBytes` at every call the real run of `p` from `s` reaches, and every reached draw is safe.
    -/
noncomputable def CallsBytes (A : AccFn) : Prog → State → Prop
  | .done, _ => True
  | .setRegs g _ _ k, s => CallsBytes A k { s with regs := g s s.regs }
  | .bump site k, s => CallsBytes A k (bumpState site s)
  | .skip ks k, s => CallsBytes A k (skipState (ks s.regs) s)
  | .peek f k, s => CallsBytes A (k (f s.regs)) s
  | .choose site u k, s =>
    u.Safe ∧ match u.run (nextLabel site s) (bumpState site s) with
      | .ok v s' => CallsBytes A (k v) s'
      | .error _ _ => True
  | .test c t e, s => if c s then CallsBytes A t s else CallsBytes A e s
  | .call c k, s =>
    CallBytes A (c s) s ∧ match (c s).run s with
      | .ok v s' => CallsBytes A (k v) s'
      | .error _ _ => True
  | .raise _, _ => True

end

/-! ## Event bookkeeping -/

theorem runBytes_self (s : State) : runBytes s s = [] := by
  simp [runBytes, eventDelta, dataVATraceV2_nil, traceBytes]

theorem runBytes_congr_left {s s' : State} (t : State) (h : s'.events = s.events) :
    runBytes s' t = runBytes s t := by
  simp only [runBytes, eventDelta, h]

private theorem prefix_congr_left {s s' t : State} (h : s'.events = s.events)
    (hp : EventsPrefix s' t) :
    EventsPrefix s t := by
  obtain ⟨δ, hδ⟩ := hp
  exact ⟨δ, by rw [hδ, h]⟩

theorem runBytes_append {s m t : State} (h1 : EventsPrefix s m) (h2 : EventsPrefix m t) :
    runBytes s t = runBytes s m ++ runBytes m t := by
  simp only [runBytes, EventsPrefix.eventDelta_append h1 h2, dataVATraceV2_append, traceBytes,
    List.flatMap_append]

theorem accBytes_append (l1 l2 : List (Bool × BitVec 64 × Nat)) :
    accBytes (l1 ++ l2) = accBytes l1 ++ accBytes l2 := by
  simp only [accBytes, List.flatMap_append]

theorem prefix_trans {s m t : State} (h1 : EventsPrefix s m) (h2 : EventsPrefix m t) :
    EventsPrefix s t := by
  obtain ⟨δ1, h1⟩ := h1
  obtain ⟨δ2, h2⟩ := h2
  exact ⟨δ1 ++ δ2, by rw [h2, h1, List.append_assoc]⟩

theorem bump_events (site : Nat) (s : State) : (bumpState site s).events = s.events := rfl

theorem skip_events (ks : List Nat) (s : State) : (skipState ks s).events = s.events := by
  unfold skipState
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact (ih (bumpState k s)).trans (bump_events k s)

theorem tr_ok {s s' t : State} (h : s'.events = s.events) {L : List VByte}
    (r : EventsPrefix s' t ∧ ∀ b, b ∈ runBytes s' t ↔ b ∈ L) : EventsPrefix s t ∧ ∀ b, b ∈ runBytes
        s t ↔ b ∈ L :=
      by
  rw [runBytes_congr_left t h] at r
  exact ⟨prefix_congr_left h r.1, r.2⟩

private theorem tr_err {s s' t : State} (h : s'.events = s.events) {L : List VByte}
    (r : EventsPrefix s' t ∧ ∀ b, b ∈ runBytes s' t → b ∈ L) : EventsPrefix s t ∧ ∀ b, b ∈ runBytes
        s t → b ∈ L :=
      by
  rw [runBytes_congr_left t h] at r
  exact ⟨prefix_congr_left h r.1, r.2⟩

/-! ## The lift -/

@[expose] public section

/-- **The lift.** If every call the real run reaches meets `CallBytes`, the run's explicit data
    bytes are the bytes
of its call log: the same set on `.ok`, a subset on an error. Events are only appended. -/
theorem prog_callBytes (A : AccFn) (p : Prog) (s : State) (h : CallsBytes A p s) :
    (∀ t, Prog.runWith (fun c => c.run) p s = .ok () t →
      EventsPrefix s t ∧ ∀ b, b ∈ runBytes s t ↔ b ∈ accBytes (accLog (fun c => c.run) A p s)) ∧
    (∀ e t, Prog.runWith (fun c => c.run) p s = .error e t →
      EventsPrefix s t ∧ ∀ b, b ∈ runBytes s t → b ∈ accBytes (accLog (fun c => c.run) A p s)) := by
  induction p generalizing s with
  | done =>
    refine ⟨fun t ht => ?_, fun e t ht => ?_⟩
    · simp only [Prog.runWith, EStateM.Result.ok.injEq, true_and] at ht
      subst ht
      exact ⟨EventsPrefix.refl s, by simp [runBytes_self, accLog, accBytes]⟩
    · simp [Prog.runWith] at ht
  | setRegs g fp frames k ih =>
    have hk := ih { s with regs := g s s.regs } h
    simp only [Prog.runWith, accLog]
    exact ⟨fun t ht => tr_ok (s' := { s with regs := g s s.regs }) rfl (hk.1 t ht), fun e t ht => tr_err (s' := { s with regs := g s s.regs }) rfl (hk.2 e t ht)⟩
  | bump site k ih =>
    have hk := ih (bumpState site s) h
    simp only [Prog.runWith, accLog]
    exact ⟨fun t ht => tr_ok (bump_events site s) (hk.1 t ht),
           fun e t ht => tr_err (bump_events site s) (hk.2 e t ht)⟩
  | skip ks k ih =>
    have hk := ih (skipState (ks s.regs) s) h
    simp only [Prog.runWith, accLog]
    exact ⟨fun t ht => tr_ok (skip_events _ s) (hk.1 t ht),
           fun e t ht => tr_err (skip_events _ s) (hk.2 e t ht)⟩
  | peek f k ih =>
    simp only [Prog.runWith, accLog]
    exact ih (f s.regs) s h
  | choose site u k ih =>
    simp only [CallsBytes] at h
    obtain ⟨hu, hk⟩ := h
    obtain ⟨v, hv⟩ := undef_pure u hu (nextLabel site s) (bumpState site s)
    simp only [hv] at hk
    have r := ih v (bumpState site s) hk
    simp only [Prog.runWith, accLog, hv]
    exact ⟨fun t ht => tr_ok (bump_events site s) (r.1 t ht),
           fun e t ht => tr_err (bump_events site s) (r.2 e t ht)⟩
  | test c t' e' iht ihe =>
    simp only [CallsBytes] at h
    simp only [Prog.runWith, accLog]
    cases hc : c s
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact ihe s h
    · simp only [hc, ↓reduceIte] at h ⊢
      exact iht s h
  | call c k ih =>
    simp only [CallsBytes] at h
    obtain ⟨⟨hok, herr⟩, hk⟩ := h
    simp only [Prog.runWith, accLog]
    cases o : (c s).run s with
    | error e u =>
      obtain ⟨pu, bu⟩ := herr e u o
      refine ⟨fun t ht => by simp [o] at ht, fun e' t ht => ?_⟩
      simp only [o, EStateM.Result.error.injEq] at ht
      obtain ⟨-, rfl⟩ := ht
      refine ⟨pu, fun b hb => ?_⟩
      rw [accBytes_append, List.mem_append]
      exact .inl (bu b hb)
    | ok v u =>
      obtain ⟨pu, bu⟩ := hok v u o
      simp only [o] at hk
      have r := ih v u hk
      refine ⟨fun t ht => ?_, fun e t ht => ?_⟩
      · obtain ⟨pt, bt⟩ := r.1 t ht
        refine ⟨prefix_trans pu pt, fun b => ?_⟩
        rw [runBytes_append pu pt, accBytes_append, List.mem_append, List.mem_append, bu b, bt b]
      · obtain ⟨pt, bt⟩ := r.2 e t ht
        refine ⟨prefix_trans pu pt, fun b hb => ?_⟩
        rw [runBytes_append pu pt, List.mem_append] at hb
        rw [accBytes_append, List.mem_append]
        exact hb.elim (fun h => .inl ((bu b).1 h)) (fun h => .inr (bt b h))
  | raise e =>
    refine ⟨fun t ht => by simp [Prog.runWith] at ht, fun e' t ht => ?_⟩
    simp only [Prog.runWith, EStateM.Result.error.injEq] at ht
    obtain ⟨-, rfl⟩ := ht
    exact ⟨EventsPrefix.refl s, by simp [runBytes_self]⟩

end

end IsaWitness.Std.Leak
