/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.Sve.DropFinal
import all IsaWitness.Std.Base.Schema.Defs

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Prog
set_option autoImplicit false

private theorem bind_error {α : Type} {s t : State} {e : Sail.Error exception}
    (f : SailM α) (k l : α → SailM Unit)
    (ih : ∀ v u, k v u = .error e t → l v u = .error e t)
    (h : (f >>= k) s = .error e t) : (f >>= l) s = .error e t := by
  simp only [Bind.bind, EStateM.bind] at h ⊢
  cases eq : f s with
  | error err u => simp only [eq] at h; exact h
  | ok v u => simp only [eq] at h; exact ih v u h

/-- The entire error state survives, including every earlier draw, memory
effect and register change. No assumption about the cause of the failure. -/
public theorem dropFinal_error {p : Prog} {s t : State} {e : Sail.Error exception}
    (h : p.run s = .error e t) : p.dropFinal.run s = .error e t := by
  induction p generalizing s with
  | done => exact h
  | raise => exact h
  | setRegs g fp fr k ih =>
    rw [dropFinal]
    split
    · rename_i hk
      have eq : k = .done := by cases k <;> first | rfl | contradiction
      subst k
      change EStateM.Result.ok () _ = EStateM.Result.error _ _ at h
      contradiction
    · exact ih (s := {s with regs := g s s.regs}) h
  | bump site k ih =>
    exact bind_error (PreSail.occLabel site) (fun _ => k.run) (fun _ => k.dropFinal.run)
      (fun _ _ => ih) h
  | skip sites k ih =>
    exact bind_error (skipSites (sites s.regs)) (fun _ => k.run) (fun _ => k.dropFinal.run)
      (fun _ _ => ih) h
  | peek f k ih => exact ih (f s.regs) h
  | choose site u k ih =>
    exact bind_error (PreSail.occLabel site) (fun l => u.run l >>= fun v => (k v).run)
      (fun l => u.run l >>= fun v => (k v).dropFinal.run)
      (fun l _ => bind_error (u.run l) _ _ (fun v _ => ih v)) h
  | test c a b ia ib =>
    change (if c s then a.run else b.run) s = _ at h
    change (if c s then a.dropFinal.run else b.dropFinal.run) s = _
    cases he : c s <;> simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> first | exact ia h | exact ib h
  | call c k ih =>
    exact bind_error ((c s).run) (fun v => (k v).run) (fun v => (k v).dropFinal.run)
      (fun v _ => ih v) h

end IsaWitness.Std.Prog
