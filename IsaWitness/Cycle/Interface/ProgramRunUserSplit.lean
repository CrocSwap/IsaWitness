/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.ProgramRunUserOk

@[expose] public noncomputable section

/-! # Cycle.ProgramRunUserSplit: foundational (statements only; D1746, D-NIGHT-1216).

`CycleKeepsUserOk` uses one predicate `P` both cycle to cycle (assumed at `seeReset s`, concluded
at `seeReset t`) and at call sites (inside `FormAvoidsOk S P`). The exception kinds' frames need,
at the call site, `Debug.Off ∧ Debug.UserCtx ∧ ExecFrame` (sve-c, entryTaken's route). Those read
EDSCR and `__ThisInstrEnc`, which are not `cfgLocs`-determined (EDSCR is in the prefix and end
footprints), so they cannot be part of a cycle-to-cycle `P` (l6-prove, reviewer-2).

This module splits the two roles:
- `Pcfg`: cycle to cycle. Assumed at `seeReset s`, concluded at `seeReset t`; the export proves
  `PDetermined Pcfg cfgLocs` (the debug counts `≠ -1`, no transaction).
- `Pcall`: at call sites, inside `FormAvoidsOk S Pcall`. It is never assumed: the proof derives it
  at every call site (from S3 at the execution start and a frame through the program), so a
  stronger `Pcall` makes the cards' per-form obligation easier and the theorem harder.
- `S` / `Scall`: the same split for call arguments. `S` is the card's run scope (`S3RunScope`,
  `S3RetryScope`: assumed). `Scall` is the call-site scope inside `FormAvoidsOk`, never assumed:
  the proof derives it at every call site, e.g. `Scall := S ∧ PartTakenQ` from `S` and the
  census's per-call `excArgs` (which bounds `fpAccessTrap el` and `takeException`'s target to
  EL ≥ 1). `LandScopeQ357S` alone is `True` on `.exc` calls (sve-c, reviewer-2 HIGH-1 reopened).
- `avoidLocs`: the locations the forms' writes and call frames must avoid (`cfgLocs` plus the
  locations `Pcall` reads, which the program frame carries); `cfgLocs` stays the cycle frame's list.
`CallOkUnder` and `FormAvoidsOk` are reused from ProgramRunUserOk. Its docstring's claim that `S`
bounds `fpAccessTrap el` is wrong for `S = LandScopeQ357S`; `Scall` is where that bound lives.
`CycleKeepsUserSplit` supersedes `CycleKeepsUserOk` (`docs/statements/SUPERSEDED-D1746.md`). -/

set_option autoImplicit false

namespace IsaWitness.Std.Cycle
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle.Proof

/-- **M1a (P5) statement**, split: `S` the card's run scope, `Scall` the call-site scope; `Pcfg`
cycle to cycle, `Pcall` at call sites. -/
def CycleKeepsUserSplit (canon : InventoryWitnesses)
    (S Scall : ∀ {α : Type}, State → Call α → Prop) (Pcfg Pcall : State → Prop)
    (cfgLocs avoidLocs : List Loc) : Prop :=
  ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)
    (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) (t : State) (w : BitVec 32)
    (sF : State),
    S3HypFullG canon inv (seeReset s) c acc → CfgScope (seeReset s) →
    WitnessedRetry inv (seeReset s) c acc → S3RunScope real S inv (seeReset s) →
    S3RetryScope real S inv (seeReset s) →
    __FetchInstr (seeReset s).regs._PC (seeReset s) = .ok (.__A64, w) sF →
    FormAvoidsOk Scall Pcall inv avoidLocs w → CycleReadyKept (seeReset s) → Pcfg (seeReset s) →
    UserCycle real inv s t → CycleReadyKept (seeReset t) ∧ Pcfg (seeReset t)

/-- Non-vacuity of `CycleKeepsUserSplit canon S Pcfg Pcall cfgLocs avoidLocs` at the card's `real`:
some SEE-reset state meets every hypothesis, the run scopes included, for a word whose forms meet
`FormAvoidsOk Scall Pcall` over `avoidLocs`. -/
def CycleKeepsUserSplitWitness (real : Type) [SailReal real] (canon : InventoryWitnesses)
    (S Scall : ∀ {α : Type}, State → Call α → Prop) (Pcfg Pcall : State → Prop)
    (avoidLocs : List Loc) : Prop :=
  ∃ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor)
    (w : BitVec 32) (sF : State),
    S3HypFullG canon inv (seeReset s) c acc ∧ CfgScope (seeReset s) ∧
    WitnessedRetry inv (seeReset s) c acc ∧ S3RunScope real S inv (seeReset s) ∧
    S3RetryScope real S inv (seeReset s) ∧
    __FetchInstr (seeReset s).regs._PC (seeReset s) = .ok (.__A64, w) sF ∧
    FormAvoidsOk Scall Pcall inv avoidLocs w ∧ CycleReadyKept (seeReset s) ∧ Pcfg (seeReset s)

end IsaWitness.Std.Cycle
