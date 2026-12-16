/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.ProgramRunUser

@[expose] public noncomputable section

/-! # Cycle.ProgramRunUserOk: foundational (statements only; D1746, boss 06:04Z option 1 + 2b).

`FormAvoids` (ProgramRun) requires `CallFrames k d.writes` for every call kind of a form. The only
proved footprint of the exception-shaped and memory call kinds is `memCallWrites`, which no data
form's writes contain and which overlaps the configuration locations (TSTATE, MDSCR_EL1, the
debug-resource counts). So `FormAvoids` fails for every word and `CycleKeepsUser` is vacuous
(l6-prove, sve-c; 2026-12-16).

This module states the honest frames:
- per call (option 1): each call kind has some footprint `ws` that avoids `ls`;
- on the cycle's own paths (option 2b): an `InstrCycle` continues only through `.ok` results. Its
  normal arm is `.ok`; the taken arm needs the state after the exception entry at EL0; the SEE arm
  needs a SEE error. So a call may be framed by `CallOkUnder P`: from a call-site state meeting
  `P`, a normal return changes registers only within its footprint, an error result is never SEE,
  and an `ExceptionTaken` result is not at EL0 (exception-shaped kinds: `ExcCallOk`).
`CycleKeepsUserOk` is `CycleKeepsUser` with `FormAvoidsOk`; it supersedes `CycleKeepsUser`
(listed in `docs/statements/SUPERSEDED-D1746.md`). Memory kinds (loads and stores, in scope for the
first cards) are covered by `CallOkUnder P` with a call-site `P` that kills the lazy debug-count
draws and the transactional abort (`Readiness.DebugResourcesWellFormed` admits `-1`, so it is not
enough by itself). -/

set_option autoImplicit false

namespace IsaWitness.Std.Cycle
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle.Proof

/-- A call of kind `k` on the cycle's own paths, within the S3 call scope `S` (the per-call
argument premise `S3RunScope` gives at every call site, e.g. `fpAccessTrap el` only with
`el ∈ {1, 2}`: reviewer-2 HIGH-1) and from a call-site state meeting `P`: a normal return changes
registers only within `ws`; an error result is never SEE, and an `ExceptionTaken` result is not at
EL0 unless it too changes registers only within `ws` (a halting debug event ends in
`ExceptionTaken` at EL0, writing EDSCR/DLR/DSPSR: l6-prove, reviewer-2). A non-`User` error (an
assertion) cannot occur inside an `InstrCycle` (`__TopLevel` returns `.ok`), so it is left
unconstrained. `P` is the prover's call-site precondition (e.g. debug counts chosen, no
transaction): it rules out lazy initialisations on `.ok` paths (the debug-count draws
`if NUM_WATCHPOINTS == -1 then writeReg …`) and transactional aborts (reviewer-2). -/
def CallOkUnder (S : ∀ {α : Type}, State → Call α → Prop) (P : State → Prop) (k : CallKind)
    (ws : List Loc) : Prop :=
  ∀ {α : Type} (c : Call α), c.kind = k → ∀ s : State, S s c → P s →
    (∀ v s', (c.run : SailM α) s = .ok v s' →
      ∀ l : Loc, (∀ x ∈ ws, x.overlaps l = false) → Agree [l] s.regs s'.regs) ∧
    (∀ e s', (c.run : SailM α) s = .error e s' →
      (e = .User (.Error_ExceptionTaken ()) → s'.regs.PSTATE.EL ≠ 0#2 ∨
        ∀ l : Loc, (∀ x ∈ ws, x.overlaps l = false) → Agree [l] s.regs s'.regs) ∧
      ∀ x, e = .User x → IsSEE x = false)

/-- l6-prove's exception-shaped kinds: `CallOkUnder S P k []` (a normal return keeps every
register). -/
abbrev ExcCallOk (S : ∀ {α : Type}, State → Call α → Prop) (P : State → Prop) (k : CallKind) :
    Prop :=
  CallOkUnder S P k []

/-- `FormAvoids` with per-call frames (option 1), or frames on the cycle's own paths under the
call-site precondition `P` (option 2b; exception-shaped and memory kinds). -/
def FormAvoidsOk (S : ∀ {α : Type}, State → Call α → Prop) (P : State → Prop)
    (inv : InventoryWitnesses) (ls : List Loc) (w : BitVec 32) : Prop :=
  ∀ d : DecodedForm inv, (classify inv w = some d ∨ ∃ see, classifyAbove inv see w = some d) →
    (∀ x ∈ d.witness.effects.writes, ∀ l ∈ ls, x.overlaps l = false) ∧
    ∀ k ∈ d.witness.effects.calls,
      ∃ ws, (CallFrames k ws ∨ CallOkUnder S P k ws) ∧ ∀ x ∈ ws, ∀ l ∈ ls, x.overlaps l = false

/-- The S3 call scope `S` on the SEE-retry first pass: `S3RunScope` covers the executing program
only; the first-pass program of `classify`'s form, which raises SEE, also meets `S` at every call
(l6-prove). A card proves it as it proves `S3RunScope`. -/
def S3RetryScope (real : Type) [SailReal real] (S : ∀ {α : Type}, State → Call α → Prop)
    (inv : InventoryWitnesses) (s : State) : Prop :=
  ∀ sF sX drawn w (d0 : DecodedForm inv) (c0 : Case d0.witness.spec.Fields),
    ReachExec s sF sX drawn w → classify inv w = some d0 → c0 ∈ d0.witness.spec.cases →
    c0.ctx.Holds sX.regs → (c0.prog real d0.fields).CallArgs S (fun _ => True)

/-- `P` is determined by the register locations `ls`: states agreeing on `ls` agree on `P`. The P5
export proves it for its `P` with `ls = cfgLocs`. -/
def PDetermined (P : State → Prop) (ls : List Loc) : Prop :=
  ∀ s s' : State, Agree ls s.regs s'.regs → P s → P s'

/-- **M1a (P5) statement**: `CycleKeepsUser` with `FormAvoidsOk S P`. `SEE ∉ cfgLocs`. The export
fixes `P` (l6-prove: the three debug counts `≠ -1`, since `DebugResourcesWellFormed` admits `-1`;
and no transaction, `¬FEAT_TME ∨ TSTATE.depth = 0`), with `PDetermined P cfgLocs`. Halting debug
events are framed by `CallOkUnder`'s error clause, not excluded by `P` (EDSCR is not in
`cfgLocs`). `P` is assumed at `seeReset s` and
concluded at `seeReset t`, so a card chains it with `CycleReadyKept`; the proof carries it to every
call site by the frame on its determining locations. -/
def CycleKeepsUserOk (canon : InventoryWitnesses) (S : ∀ {α : Type}, State → Call α → Prop)
    (P : State → Prop) (cfgLocs : List Loc) : Prop :=
  ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)
    (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) (t : State) (w : BitVec 32)
    (sF : State),
    S3HypFullG canon inv (seeReset s) c acc → CfgScope (seeReset s) →
    WitnessedRetry inv (seeReset s) c acc → S3RunScope real S inv (seeReset s) →
    S3RetryScope real S inv (seeReset s) →
    __FetchInstr (seeReset s).regs._PC (seeReset s) = .ok (.__A64, w) sF →
    FormAvoidsOk S P inv cfgLocs w → CycleReadyKept (seeReset s) → P (seeReset s) →
    UserCycle real inv s t → CycleReadyKept (seeReset t) ∧ P (seeReset t)

/-- Non-vacuity of `CycleKeepsUserOk canon S P cfgLocs` at the card's `real`: some SEE-reset state
meets every hypothesis, the run scopes included (reviewer-2), for a word whose forms meet
`FormAvoidsOk S P`. -/
def CycleKeepsUserOkWitness (real : Type) [SailReal real] (canon : InventoryWitnesses)
    (S : ∀ {α : Type}, State → Call α → Prop) (P : State → Prop) (cfgLocs : List Loc) : Prop :=
  ∃ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor)
    (w : BitVec 32) (sF : State),
    S3HypFullG canon inv (seeReset s) c acc ∧ CfgScope (seeReset s) ∧
    WitnessedRetry inv (seeReset s) c acc ∧ S3RunScope real S inv (seeReset s) ∧
    S3RetryScope real S inv (seeReset s) ∧
    __FetchInstr (seeReset s).regs._PC (seeReset s) = .ok (.__A64, w) sF ∧
    FormAvoidsOk S P inv cfgLocs w ∧ CycleReadyKept (seeReset s) ∧ P (seeReset s)

end IsaWitness.Std.Cycle
