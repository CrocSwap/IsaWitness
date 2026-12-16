/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.ProgramRunS3

@[expose] public noncomputable section

/-! # Cycle.ProgramRunUser: foundational (statements only; D1746).

The per-instruction step of a user program is a cycle from the SEE-reset state (`seeReset`): the
model never resets the SEE decode latch, and every form's decode prefix leaves
`SEE = seeIndex ≥ 0` (sve-byte, D1746), so `UserReadyCycle.seeClean` fails after any
instruction. OSWitness's machine cycle (`Machine.SailCycleV42 s t := __TopLevel (resetSeeV42 s)
= .ok () t`) and the CT boundary reset SEE before each cycle; `seeReset` is the same function
(`{ s with regs := SEE.set (-1) }`), and equal by `rfl` to D306's `L1.resetSeeState`
(`seeReset_eq_resetSeeState`). This is Doug's D306 convention: the ASL decode-local `SEE` is
per-instruction state, reset at each cycle boundary; CT's `BoundaryRun` already relies on it, so
this adds no trust. `SEE` must NOT be in `cfgLocs`: every form writes it (`censusWritesFp`), so
with `SEE ∈ cfgLocs` `FormAvoids` fails for every word and `CycleKeepsUser` is vacuous;
`CycleKeepsUserWitness` is the required non-vacuity check (reviewer-2, boss D306 directive).

This module restates the M1 statements over that step:
- `UserCycle` = `InstrCycle` from `seeReset s`;
- `CycleKeepsUser` (M1a P5): the S3 hypotheses at `seeReset s` and a cycle keep `CycleReadyKept`
  at `seeReset t`; `SEE ∉ cfgLocs`. It supersedes `ProgramRunS3.CycleKeepsS3`, which is FALSE
  if `SEE ∉ cfgLocs` (its conclusion needs `SEE t < 0`) and VACUOUS if `SEE ∈ cfgLocs`;
- the run statements generic in the step relation (`StepSafeG`, `StepProgG`, `OracleKeptG`,
  `RunG`, `StepFactsG`, `EntryToReturnG`), instantiated by a card with `UserCycle real inv`. -/

set_option autoImplicit false

namespace IsaWitness.Std.Cycle
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle.Proof

/-- The SEE-reset state: the decode latch cleared before a cycle (as OSWitness `resetSeeV42`). -/
def seeReset (s : State) : State := { s with regs := Register.SEE.set (-1) s.regs }

/-- One user instruction step: an `.instr` cycle (no exception, ends at EL0) from `seeReset s`. -/
def UserCycle (real : Type) [SailReal real] (inv : InventoryWitnesses) (s t : State) : Prop :=
  InstrCycle real inv (seeReset s) t

/-- **M1a (P5) statement over the user step.** Under the hypotheses a card passes to S3 for this
cycle, at the SEE-reset state, a cycle whose fetched word's forms avoid `cfgLocs` keeps
`CycleReadyKept` at the next SEE-reset state. -/
def CycleKeepsUser (canon : InventoryWitnesses) (S : ∀ {α : Type}, State → Call α → Prop)
    (cfgLocs : List Loc) : Prop :=
  ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)
    (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) (t : State) (w : BitVec 32)
    (sF : State),
    S3HypFullG canon inv (seeReset s) c acc → CfgScope (seeReset s) →
    WitnessedRetry inv (seeReset s) c acc → S3RunScope real S inv (seeReset s) →
    __FetchInstr (seeReset s).regs._PC (seeReset s) = .ok (.__A64, w) sF →
    FormAvoids inv cfgLocs w → CycleReadyKept (seeReset s) → UserCycle real inv s t →
    CycleReadyKept (seeReset t)

/-- Non-vacuity of `CycleKeepsUser canon S cfgLocs`: some SEE-reset state meets its hypotheses
for some fetched word whose forms avoid `cfgLocs` (e.g. the ADD pilot). Proved alongside the
final `cycleKeepsUser` at the release `cfgLocs`. -/
def CycleKeepsUserWitness (canon : InventoryWitnesses) (cfgLocs : List Loc) : Prop :=
  ∃ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor)
    (w : BitVec 32) (sF : State),
    S3HypFullG canon inv (seeReset s) c acc ∧ CfgScope (seeReset s) ∧
    WitnessedRetry inv (seeReset s) c acc ∧
    __FetchInstr (seeReset s).regs._PC (seeReset s) = .ok (.__A64, w) sF ∧
    FormAvoids inv cfgLocs w ∧ CycleReadyKept (seeReset s)

/-- `n` consecutive steps of a step relation. With `UserCycle`, consecutive cycles chain through
the D306 SEE reset, as CT's `BoundaryRun` does. -/
inductive RunG (step : State → State → Prop) : Nat → State → State → Prop where
  | zero (s : State) : RunG step 0 s s
  | succ {n : Nat} {s u t : State} : step s u → RunG step n u t → RunG step (n + 1) s t

/-- Step safety for a code region, for a step relation. -/
def StepSafeG (step : State → State → Prop) (I : BitVec 64 → State → Prop)
    (inRegion : BitVec 64 → Prop) (rank : BitVec 64 → State → Nat) (ret : BitVec 64) : Prop :=
  ∀ pc s t, inRegion pc → s.regs._PC = pc → I pc s → step s t →
    I t.regs._PC t ∧
      (t.regs._PC = ret ∨ (inRegion t.regs._PC ∧ rank t.regs._PC t < rank pc s))

/-- Step progress under an oracle `Q`, for a step relation. -/
def StepProgG (step : State → State → Prop) (I : BitVec 64 → State → Prop)
    (inRegion : BitVec 64 → Prop) (Q : State → Prop) : Prop :=
  ∀ pc s, inRegion pc → s.regs._PC = pc → I pc s → Q s → ∃ t, step s t

/-- Steps keep the oracle `Q`. -/
def OracleKeptG (step : State → State → Prop) (Q : State → Prop) : Prop :=
  ∀ s t, step s t → Q s → Q t

/-- Step facts (safety with progress) for a step relation. -/
def StepFactsG (step : State → State → Prop) (I : BitVec 64 → State → Prop)
    (inRegion : BitVec 64 → Prop) (rank : BitVec 64 → State → Nat) (ret : BitVec 64) : Prop :=
  ∀ pc s, inRegion pc → s.regs._PC = pc → I pc s →
    ∃ t, step s t ∧ I t.regs._PC t ∧
      (t.regs._PC = ret ∨ (inRegion t.regs._PC ∧ rank t.regs._PC t < rank pc s))

/-- **M1b (entry to return), for a step relation.** -/
def EntryToReturnG : Prop :=
  ∀ (step : State → State → Prop) (I : BitVec 64 → State → Prop)
    (inRegion : BitVec 64 → Prop) (rank : BitVec 64 → State → Nat) (ret : BitVec 64) (s : State),
    StepFactsG step I inRegion rank ret → inRegion s.regs._PC → I s.regs._PC s →
    ∃ n t, RunG step n s t ∧ t.regs._PC = ret ∧ I ret t

/-- The split gives the step facts for `I ∧ Q`, for a step relation. -/
def StepSplitG : Prop :=
  ∀ (step : State → State → Prop) (I : BitVec 64 → State → Prop)
    (inRegion : BitVec 64 → Prop) (rank : BitVec 64 → State → Nat) (ret : BitVec 64)
    (Q : State → Prop),
    StepSafeG step I inRegion rank ret → StepProgG step I inRegion Q → OracleKeptG step Q →
    StepFactsG step (fun pc s => I pc s ∧ Q s) inRegion rank ret

end IsaWitness.Std.Cycle
