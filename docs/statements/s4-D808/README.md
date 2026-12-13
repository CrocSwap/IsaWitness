# S4 amendment D808 (Doug-approved 2026-12-13; signature pending on this diff)

Proposed by l4-fidelity with cycle-design's findings (boss D807, Doug D808). Each change fixes a path
on which the signed `s4_fetchInstr_stmt` is FALSE, not merely hard to prove:

* D1 `ExceptionOutcome` -> `ExceptionOutcomeFrom fetchEntryFp` (FetchOutcome.exc and conjunct 2), as
  signed S3 measures fetch entries. `__FetchInstr` writes `BTypeCompatible := false` before any fetch
  exception (model ArmFull/Fn/M1197.lean:353, an unconditional `writeReg`, M0050:138). Entry never
  writes it, `entryFootprint` and the entry sub-footprints exclude it, and no cycle precondition pins
  it. So with `s.BTypeCompatible = true` the Receipt's frame fails. (ExceptionOutcomeFrom also admits
  el = 3 and guards FAR by `reportsFar`, both already signed for S3.)
* D2 `FetchOutcome.ok` bound `pa a g p` against `Translate.Outcome.ok (pa) (attrs) (nG) (gp)`
  (Arch/Interface/Translate/Spec.lean:285), so it said `InGuardedPage = nG`, but the model sets it
  from GP. The binders are renamed `pa a nG gp`, with `InGuardedPage = gp`. (cycle-design: Lean
  rejects the old form.)
* H4 `hil` (PSTATE.IL = 0): `AArch64_CheckIllegalState` runs after `AArch64_MemSingle_read`
  (M1197:361), so a hardware access-flag update changes `t.mem` before the illegal-state entry, while
  the Receipt requires `t.mem = s.mem`. This is the reason signed S3 Hyp `hnoIllegal` gives. The
  docstring's `PSTATE.IL = 1` clause is removed.

Withdrawn before signature (not false paths; proof glue only):
* H1 residuals = []: signed TranslateEquiv leaves the oracle's `choiceState` unchanged on every
  in-scope run, so `hchoice` holds without it.
* H2 PSTATE.SS = 0: with `MDSCR_EL1.SS = 0` (`Cfg.debugOff`), `CheckSoftwareStep` raises nothing
  and only writes `__InstructionStep := false`, which `fetchEntryFp` covers.
* H3 NonSecureCycle: no false path shown.

Files: `s4-D808.diff` (hunks for `IsaWitness/Cycle/Interface/S4.lean` and the signed text
`docs/statements/new-card/SignedProps.lean.txt`; both apply byte-exactly), `amended/SignedProps.lean.txt`
(the root text with the diff applied; the SIGNED-REFSET row is repointed here, as D677 did for S1).
