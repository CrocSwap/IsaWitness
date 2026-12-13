/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Model.Closure.Core
public meta import Lean

public section

namespace IsaWitness.Std.Kit.Closure.Events
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure (M St)
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- Closure for a program property whose primitive log events must satisfy a predicate.

A composite memory write is an explicit rule, so an event predicate can permit the memory
operation without admitting arbitrary log events. -/
structure ClosedOnEvents (P : ∀ {α : Type}, M α → Prop) (allowed : Event → Prop) : Prop where
  pure : ∀ {α : Type} (a : α), P (pure a : M α)
  bind : ∀ {α β : Type} (p : M α) (f : α → M β), P p → (∀ a, P (f a)) → P (p >>= f)
  throw : ∀ {α : Type} (e : Sail.Error ArmFull.exception), P (EStateM.throw e : M α)
  readReg : ∀ {α : Type} (r : RegisterRef ArmFull.Regs α), P (readReg r : M α)
  logEvent : ∀ (e : Sail.ConcurrencyInterfaceV1.Event), allowed e → P (Sail.ConcurrencyInterfaceV1.PreSail.logEvent e : M Unit)
  occLabel : ∀ (n : Nat), P (occLabel n : M ChoiceLabel)
  chooseAt : ∀ (q : Sail.Primitive) (l : ChoiceLabel), P (Sail.ConcurrencyInterfaceV1.PreSail.chooseAt q l : M q.reflect)
  choose : ∀ (q : Sail.Primitive), P (Sail.ConcurrencyInterfaceV1.PreSail.choose q : M q.reflect)
  memRead : ∀ {n vasize pa_size : Nat} {ts : Type} (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak),
    P (Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read req : M _)
  memWrite : ∀ {n vasize pa_size : Nat} {ts : Type} (req : Mem_write_request n vasize (BitVec pa_size) ts Arch.arch_ak),
    P (Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_write req : M _)
  writeByte : ∀ (a : Nat) (v : BitVec 8), P (Sail.ConcurrencyInterfaceV1.PreSail.writeByte a v : M PUnit)
  /-- exception handling (`sailTryCatch`: the instruction-level handler of `ExecuteA64`/`ExecuteA32`/`ExecuteT32`) -/
  tryCatch : ∀ {α : Type} (p : M α) (h : Sail.Error ArmFull.exception → M α), P p → (∀ e, P (h e)) →
    P (EStateM.tryCatch p h : M α)

section Generic
variable {P : ∀ {α : Type}, M α → Prop} {allowed : Event → Prop} (C : ClosedOnEvents P allowed)
include C

end Generic

open Lean Elab Tactic Meta in
/-- `pure x` closed by `C.pure` at the goal's OWN type argument (assigned without unification: after a match in
a type has been compiled to `dite`/`Eq.rec`, `x`'s type and the goal's type argument are defeq but the
elaborator's unifier can give up on them; the kernel checks the assignment). -/
elab "events_pure " c:term:max : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let (_, p, isRun) ← IsaWitness.Std.Kit.Closure.goalProgram t
  if isRun then throwError "run form"
  unless p.isAppOfArity ``Pure.pure 4 do throwError "not pure"
  let cE ← Term.elabTerm c none
  let cTy ← whnf (← inferType cE)
  unless cTy.isAppOfArity ``ClosedOnEvents 2 do throwError "not an event closure proof"
  let pf := mkAppN (mkConst ``ClosedOnEvents.pure) #[cTy.getArg! 0, cTy.getArg! 1, cE, p.getArg! 2, p.getArg! 3]
  g.assign pf
  replaceMainGoal []

/-- One head-directed step for the property whose closure proof is `C`. -/
syntax "events_heads " term:max : tactic
/-- Primitive fallbacks by definitional unfolding (Sail wrappers such as `ArmFull.readReg`). -/
syntax "events_prims " term:max : tactic
end IsaWitness.Std.Kit.Closure.Events
