/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.Core.Banks
public import IsaWitness.ModelIface.Step.Interface.Observation

@[expose] public noncomputable section
namespace IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Leak
set_option autoImplicit false

/-- Two states agree on `WalkRegsEq`, non-memory non-register fields (`choiceState`, `choiceOcc`,
`tags`, `cycleCount`, `sailOutput`, `events`), and all memory bytes in `pubMem`. -/
structure SamePub (pubMem : Nat → Prop) (s1 s2 : State) : Prop where
  regs : WalkRegsEq s1.regs s2.regs
  choiceState : s1.choiceState = s2.choiceState
  choiceOcc : s1.choiceOcc = s2.choiceOcc
  tags : s1.tags = s2.tags
  cycleCount : s1.cycleCount = s2.cycleCount
  sailOutput : s1.sailOutput = s2.sailOutput
  events : s1.events = s2.events
  mem : ∀ pa, pubMem pa → s1.mem.get? pa = s2.mem.get? pa

/-- Two states have identical non-register state (`mem`, `events`, `choiceState`, `choiceOcc`,
`sailOutput`, `cycleCount`) and registers related by `WalkRegsEq`. -/
def SameNonReg (s1 s2 : State) : Prop :=
  WalkRegsEq s1.regs s2.regs ∧ { s1 with regs := s2.regs } = s2

/-- Single-run register + `pubMem` congruence of `m` under state invariant `scope`.
Wrapped as a `structure` (not a bare Pi-type) so `intro` in `walk_congr_step` never unfolds it. -/
structure WalkCongrOn (scope : State → Prop) {α : Type} (m : SailM α) : Prop where
  appends : ∀ (s1 t1 : State) (a : α), scope s1 → m s1 = .ok a t1 →
    ∃ es, t1.events.toList = s1.events.toList ++ es
  run : ∀ (pubMem : Nat → Prop) (s1 s2 t1 : State) (a : α),
    scope s1 → SamePub pubMem s1 s2 → m s1 = .ok a t1 →
    (∀ pa ∈ (eventDelta s1 t1).flatMap readBytes, pubMem pa) →
    ∃ t2, m s2 = .ok a t2 ∧ SamePub pubMem t1 t2

/-- Unscoped single-run register + `pubMem` congruence. -/
def WalkCongr {α : Type} (m : SailM α) : Prop :=
  WalkCongrOn (fun _ => True) m

/-- Early-return (`SailME`) single-run congruence. -/
def WalkCongrE {ε α : Type} (m : SailME ε α) : Prop :=
  WalkCongr (ExceptT.run m)

/-- Scoped early-return (`SailME`) single-run congruence. -/
def ScopedCongrE (scope : State → Prop) {ε α : Type} (m : SailME ε α) : Prop :=
  WalkCongrOn scope (ExceptT.run m)

end IsaWitness.ModelIface.Step.TwoRun.WalkCongr
