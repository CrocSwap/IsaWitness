/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.GenRules

@[expose] public noncomputable section
/-!
# D2731: `RegsSame p` — computations that never modify `u.regs` on any exit
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.MemModel.Bridge

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
set_option autoImplicit false

def RegsSame {α : Type} (p : M α) : Prop :=
  ∀ u : St, (finSt (p u)).regs = u.regs

theorem rs_ok {α : Type} {p : M α} (hp : RegsSame p) {u t : St} {a : α}
    (h : p u = .ok a t) : t.regs = u.regs := by
  have := hp u; rw [h] at this; exact this

theorem rs_pure {α : Type} (a : α) : RegsSame (pure a : M α) := fun _ => rfl
theorem rs_throw {α : Type} (e : Sail.Error ArmFull.exception) : RegsSame (EStateM.throw e : M α) := fun _ => rfl
theorem rs_readReg {α : Type} (r : RegisterRef ArmFull.Regs α) : RegsSame (readReg r : M α) := fun _ => rfl
theorem rs_occ (n : Nat) : RegsSame (occLabel n : M ChoiceLabel) := fun _ => rfl
theorem rs_chooseAt (q : Sail.Primitive) (l : ChoiceLabel) : RegsSame (PreSail.chooseAt q l : M q.reflect) := fun _ => rfl
theorem rs_choose (q : Sail.Primitive) : RegsSame (PreSail.choose q : M q.reflect) := fun _ => rfl
theorem rs_log (e : Sail.ConcurrencyInterfaceV1.Event) : RegsSame (PreSail.logEvent e : M Unit) := fun _ => rfl

theorem rs_bind {α β : Type} (p : M α) (f : α → M β) (hp : RegsSame p) (hf : ∀ a, RegsSame (f a)) :
    RegsSame (p >>= f) := by
  intro u
  cases hpu : p u with
  | error e t => rw [bind_err hpu]; have := hp u; rw [hpu] at this; exact this
  | ok a t => rw [bind_ok hpu]; exact (hf a t).trans (rs_ok hp hpu)

theorem rs_tryCatch {α : Type} (p : M α) (h : Sail.Error ArmFull.exception → M α)
    (hp : RegsSame p) (hh : ∀ e, RegsSame (h e)) : RegsSame (EStateM.tryCatch p h) := by
  intro u
  cases hpu : p u with
  | ok a t => simp only [EStateM.tryCatch, hpu]; exact rs_ok hp hpu
  | error e t =>
    simp only [EStateM.tryCatch, hpu]
    have ht : t.regs = u.regs := by have := hp u; rw [hpu] at this; exact this
    exact (hh e t).trans ht

theorem regsSameClosed : ClosedCore @RegsSame where
  pure := rs_pure
  throw := rs_throw
  bind := rs_bind
  chooseAt := rs_chooseAt

end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
