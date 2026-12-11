/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.Std.Model.Closure.Core

@[expose] public section

/-!
# Closure rules for register locality

`ClosedRL` requires each register read to be determined by the selected agreement.
The locality instance supplies the memory-read lemmas. The closure tactics reuse
`ev_*` and `#prop_gen`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

set_option Elab.async false

namespace IsaWitness.Std.Kit.Closure.RL
set_option autoImplicit false

open IsaWitness.Std.Kit.Closure (St M)

/-- An event that reads no memory. -/
def NotRead : Sail.ConcurrencyInterfaceV1.Event → Prop
  | .memRead .. => False
  | _ => True

/-- A program property closed under `pure`, `bind`, `throw` and the Sail library primitives. -/
structure ClosedRL (sameRegs : Regs → Regs → Prop) (P : ∀ {α : Type}, M α → Prop) : Prop where
  pure : ∀ {α : Type} (a : α), P (pure a : M α)
  bind : ∀ {α β : Type} (p : M α) (f : α → M β), P p → (∀ a, P (f a)) → P (p >>= f)
  throw : ∀ {α : Type} (e : Sail.Error ArmFull.exception), P (EStateM.throw e : M α)
  readReg : ∀ {α : Type} (r : RegisterRef ArmFull.Regs α), (∀ a b, sameRegs a b → r.get a = r.get b) →
    P (readReg r : M α)
  logEvent : ∀ (e : Sail.ConcurrencyInterfaceV1.Event), P (Sail.ConcurrencyInterfaceV1.PreSail.logEvent e : M Unit)
  occLabel : ∀ (n : Nat), P (occLabel n : M ChoiceLabel)
  chooseAt : ∀ (q : Sail.Primitive) (l : ChoiceLabel), P (Sail.ConcurrencyInterfaceV1.PreSail.chooseAt q l : M q.reflect)
  choose : ∀ (q : Sail.Primitive), P (Sail.ConcurrencyInterfaceV1.PreSail.choose q : M q.reflect)
  writeByte : ∀ (a : Nat) (v : BitVec 8), P (Sail.ConcurrencyInterfaceV1.PreSail.writeByte a v : M PUnit)
  /-- exception handling (`sailTryCatch`: the instruction-level handler of `ExecuteA64`/`ExecuteA32`/`ExecuteT32`) -/
  tryCatch : ∀ {α : Type} (p : M α) (h : Sail.Error ArmFull.exception → M α), P p → (∀ e, P (h e)) →
    P (EStateM.tryCatch p h : M α)

section Generic
variable {sameRegs : Regs → Regs → Prop} {P : ∀ {α : Type}, M α → Prop} (C : ClosedRL sameRegs P)
include C

end Generic

open Lean Elab Tactic Meta in
/-- `pure x` closed by `C.pure` at the goal's OWN type argument (assigned without unification: after a match in
a type has been compiled to `dite`/`Eq.rec`, `x`'s type and the goal's type argument are defeq but the
elaborator's unifier can give up on them; the kernel checks the assignment). -/
elab "rl_pure " c:term:max : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let (_, p, isRun) ← goalProgram t
  if isRun then throwError "run form"
  unless p.isAppOfArity ``Pure.pure 4 do throwError "not pure"
  let cE ← Term.elabTerm c none
  let cTy ← whnf (← inferType cE)
  unless cTy.isAppOfArity ``ClosedRL 2 do throwError "not a ClosedRL proof"
  let pf := mkAppN (mkConst ``ClosedRL.pure) #[cTy.getArg! 0, cTy.getArg! 1, cE, p.getArg! 2, p.getArg! 3]
  g.assign pf
  replaceMainGoal []

/-- One head-directed step for the property whose closure proof is `C`. -/
syntax "rl_heads " term:max " resolving " tactic : tactic
/-- Primitive fallbacks by definitional unfolding (Sail wrappers such as `ArmFull.readReg`). -/
syntax "rl_prims " term:max " resolving " tactic : tactic
end IsaWitness.Std.Kit.Closure.RL
