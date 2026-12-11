/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.ScalarFP.Effects
public import IsaWitness.Std.Forms.ScalarFP.Early.Defs
import all IsaWitness.Std.Forms.ScalarFP.Early.Defs

@[expose] public section

/-! Sail early return within scalar FP built from the typed effects. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

namespace IsaWitness.Std.Forms.ScalarFP

namespace Early

private theorem sail_run {result value : Type} (m : Early result value) (s : State) :
    ExceptT.run (sail m) s =
      (match m.run.sail s with
       | .ok v t => .ok (widenResult v) t
       | .error e t => .error e t) := by
  change (widenResult <$> m.run.sail) s = _
  cases h : m.run.sail s <;>
    simp only [Functor.map, EStateM.map, h]

theorem sail_pure {result value : Type} (v : value) :
    sail (pure v : Early result value) = pure v := rfl

theorem sail_exit {result value : Type} (v : result) :
    sail (exit v : Early result value) = SailME.throw v := rfl

theorem sail_lift {result value : Type} (m : Effects value) :
    sail (lift m : Early result value) = liftM m.sail := by
  show (ExceptT.mk _ : SailME result value) = ExceptT.mk _
  change (widenResult <$> (Except.ok <$> m).sail) =
    EStateM.bind m.sail (fun a => pure (.ok a))
  rw [Effects.sail_map_effect]
  funext s
  cases h : m.sail s <;>
    simp only [Functor.map, EStateM.map, EStateM.bind, h, widenResult] <;> rfl

private theorem bind_run {result a b : Type} (m : Early result a) (k : a → Early result b) (s : State) :
    ((m >>= k).run).sail s =
      match m.run.sail s with
      | .error e t => .error e t
      | .ok (.error e) t => .ok (.error e) t
      | .ok (.ok a) t => (k a).run.sail t := by
  change (Effects.sail (m.run >>= fun x => match x with
    | .ok a => (k a).run
    | .error e => pure (.error e))) s = _
  rw [Effects.sail_bind_effect]
  cases h : m.run.sail s with
  | error e t => simp only [Bind.bind, EStateM.bind, h]
  | ok v t => cases v <;> simp only [Bind.bind, EStateM.bind, h] <;> rfl

theorem sail_bind {result a b : Type} (m : Early result a) (k : a → Early result b) :
    sail (m >>= k) = (sail m >>= fun v => sail (k v)) := by
  show (ExceptT.mk _ : SailME result b) = ExceptT.mk _
  change ExceptT.run (sail (m >>= k)) = ExceptT.run (sail m >>= fun v => sail (k v))
  funext s
  rw [sail_run, bind_run]
  change _ = EStateM.bind (ExceptT.run (sail m)) (ExceptT.bindCont (fun v => sail (k v))) s
  simp only [EStateM.bind, sail_run]
  cases h : m.run.sail s with
  | error e t => rfl
  | ok v t =>
    cases v with
    | error a => rfl
    | ok a => exact (sail_run (k a) t).symm

theorem sail_if {result value : Type} (p : Prop) [Decidable p]
    (yes no : Early result value) :
    sail (if p then yes else no) = if p then sail yes else sail no := by
  split <;> rfl

theorem sail_map {result a b : Type} (f : a → b) (m : Early result a) :
    sail (f <$> m) = (f <$> sail m) := by
  rw [show f <$> m = (m >>= fun v => pure (f v)) from rfl, sail_bind]
  simp only [sail_pure]
  rfl

theorem sail_close {result : Type} (m : Early result result) :
    (close m).sail = SailME.run (sail m) := by
  unfold close SailME.run PreSail.PreSailME.run
  rw [Effects.sail_bind_effect]
  funext s
  simp only [Bind.bind, EStateM.bind, sail_run]
  cases h : m.run.sail s with
  | error e t => rfl
  | ok v t => cases v <;> rfl

end Early
end IsaWitness.Std.Forms.ScalarFP
