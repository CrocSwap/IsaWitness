/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.Std.Model.Closure.RL
public import IsaWitness.Std.Model.Tools.ReadCongr.Defs

@[expose] public section

/-!
# Programs that commute with one register write

`WKeep R p`: running `p` after writing `v` to register `R` is running `p` and then writing `v`:
`p (W R v s) = mapFin (W R v) (p s)` for every `v` and `s`, where `W R v s := { s with regs := R.set v s.regs }`.
So `p` never reads `R` and never writes anything the write to `R` overlaps. Value, exception and every other
state field agree, draws included: the write leaves `choiceState` / `choiceOcc` alone, so draws see the same
labels and the same oracle state.

`WKeep R` is `ClosedRL (sameRegs R)` (`wClosed`): a register read needs `r.get` to agree across the write, a
register write `r := x` needs `R.set v` and `r.set x` to commute. Both side conditions are closed per register by
`reg_read_eq` (definitional unfolding / bank-map laws). The generator therefore proves `WKeep R` for whole call
graphs from the code, callees first and memoised, with no decision-tree drive.

Usage (one constant per written register, since `#prop_gen` keys lemmas by the property's name):

    write_keep IgpKeep : Register.InGuardedPage       -- defines `IgpKeep`, `IgpKeep.closed`, macro-free
    #prop_gen ArmFull.Functions.AArch64_GetS1TTWParams IgpKeep IgpKeepAuto by write_keep_tac IgpKeep IgpKeepAuto

and then `WKeep.okVal_eq _ ((IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.AArch64_GetS1TTWParams r ss va)) v s :
okVal (AArch64_GetS1TTWParams r ss va (W R v s)) = okVal (AArch64_GetS1TTWParams r ss va s)`
(`okVal (m s)` is `Translate.Equiv.runVal m s` by definition).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

set_option Elab.async false

namespace IsaWitness.Std.Kit.Closure.WKeep
set_option autoImplicit false

open IsaWitness.Std.Kit.Closure (St M)
open IsaWitness.Std.Kit.Closure.RL (ClosedRL)

/-- The state after writing `v` to `R`. -/
def W {τ : Type} (R : RegisterRef Regs τ) (v : τ) (s : St) : St := { s with regs := R.set v s.regs }

/-- Apply a state map to the final state of a result. -/
def mapFin {ε α : Type} (f : St → St) : EStateM.Result ε St α → EStateM.Result ε St α
  | .ok a t => .ok a (f t)
  | .error e t => .error e (f t)

/-- Register files related by one write to `R`. -/
def sameRegs {τ : Type} (R : RegisterRef Regs τ) (a b : Regs) : Prop := ∃ v, b = R.set v a

/-- `p` commutes with every write to `R`. Irreducible, so a failed rule attempt never evaluates the program. -/
@[irreducible] def WKeep {τ : Type} (R : RegisterRef Regs τ) {α : Type} (p : M α) : Prop :=
  ∀ (v : τ) (s : St), p (W R v s) = mapFin (W R v) (p s)

section
variable {τ : Type} (R : RegisterRef Regs τ)

end

/-- Register side conditions: a read agrees across the write, a write commutes with it. -/
macro "wk_reg" : tactic => `(tactic| first
  | (intro _ _ hw; obtain ⟨_, hw⟩ := hw; subst hw; reg_read_eq)
  | (intro _ _; reg_read_eq))

end IsaWitness.Std.Kit.Closure.WKeep
