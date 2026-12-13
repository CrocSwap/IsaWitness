/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.RangeTransfer.Defs
import IsaWitness.ModelIface.Core.P.Kit.LoadStore.RangeTransfer.Defs
public import IsaWitness.ModelIface.Core.P.Kit.RangeFold
public import IsaWitness.ModelIface.Core.P.Model.Run

@[expose] public noncomputable section

/-! Effectful finite Sail ranges with one ordered program continuation for each iteration. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

namespace IsaWitness.Std.RangeTransfer

theorem program_property {α : Type} (P : Prog → Prop) (count : Nat)
    (step : Nat → α → (α → Prog) → Prog) (accum : α) (next : α → Prog)
    (each : ∀ i a k, (∀ v, P (k v)) → P (step i a k)) (finish : ∀ a, P (next a)) :
    P (program count step accum next) := by
  have induct (remaining start : Nat) (a : α) : P (programFrom start remaining step a next) := by
    induction remaining generalizing start a with
    | zero => exact finish a
    | succ n ih => exact each start a _ (ih (start + 1))
  exact induct count 0 accum

-- CORE: induction on the remaining range preserves the continuation through each successful
-- iteration.
theorem model_run {α β : Type} (count : Nat) (step : Int → α → SailM α)
    (project : α → β) (lower : Nat → β → (β → Prog) → Prog) (I : α → State → Prop)
    (step_run : ∀ (i : Nat), i < count → ∀ (a : α) (m : α → SailM Unit) (k : β → Prog)
      (s : State), I a s → (∀ a t, I a t → m a t = (k (project a)).run t) →
      EStateM.bind (step i a) m s = (lower i (project a) k).run s)
    (accum : α) (m : α → SailM Unit) (k : β → Prog) (s : State) (hs : I accum s)
    (ends : ∀ a t, I a t → m a t = (k (project a)).run t) :
    EStateM.bind (model count step accum) m s = (program count lower (project accum) k).run s := by
  have aux (remaining start : Nat) (h : start + remaining = count) (a : α) (t : State) (ht : I a t)
      (modular : (↑start - (RangeFold.bounds count).start) % (RangeFold.bounds count).step = 0) :
      EStateM.bind (IntRange.forIn'.loop (RangeFold.bounds count)
        (fun i _ x => ForInStep.yield <$> step i x) a start modular) m t =
        (programFrom start remaining lower (project a) k).run t := by
    induction remaining generalizing start a t with
    | zero =>
      have outside : ¬ (start : Int) ∈ RangeFold.bounds count := by rw [RangeFold.mem_bounds]; omega
      rw [IntRange.forIn'.loop.eq_1, dite_eq_right outside]
      exact ends a t ht
    | succ n ih =>
      have inside : start < count := by omega
      have member : (start : Int) ∈ RangeFold.bounds count :=
        RangeFold.mem_bounds.mpr ⟨by omega, by omega⟩
      rw [IntRange.forIn'.loop.eq_1, dite_eq_left member]
      have modNext : (↑(start + 1 : Nat) - (RangeFold.bounds count).start) %
          (RangeFold.bounds count).step = 0 := by simp [RangeFold.bounds]
      let rest := fun v => IntRange.forIn'.loop (RangeFold.bounds count)
        (fun i _ x => ForInStep.yield <$> step i x) v (start + 1 : Nat) modNext
      have same : EStateM.bind
          (EStateM.bind (ForInStep.yield <$> step start a) (fun v =>
            match v with
            | .done v => pure v
            | .yield v => rest v)) m t =
          EStateM.bind (step start a) (fun v => EStateM.bind (rest v) m) t := by
        cases he : step start a t <;>
          simp [Functor.map, EStateM.map, EStateM.bind, he]
      change EStateM.bind
        (EStateM.bind (ForInStep.yield <$> step start a) (fun v =>
          match v with
          | .done v => pure v
          | .yield v => rest v)) m t = _
      rw [same]
      exact step_run start inside a _ _ t ht fun v u hu =>
        ih (start + 1) (by omega) v u hu modNext
  exact aux count 0 (Nat.zero_add count) accum s hs (by simp [RangeFold.bounds])


end IsaWitness.Std.RangeTransfer
