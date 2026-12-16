# Superseded M1 statements (D1746, D306 SEE reset)

The SEE decode latch is never reset by the model, and every form sets `SEE := seeIndex ≥ 0`
(sve-byte, reviewer-2 HIGH 2026-12-16). The statements below, still on main and frozen, chain
`.instr` cycles without the D306 reset. No card or claim may cite them.

| superseded (frozen) | why | use instead (`Cycle/Interface/ProgramRunUser`) |
|---|---|---|
| `Cycle.CycleKeeps` (ProgramRun) | no S3 hypotheses; no SEE reset | `CycleKeepsUser` |
| `Cycle.CycleKeepsS3` (ProgramRunS3) | false if `SEE ∉ cfgLocs`, vacuous if `SEE ∈ cfgLocs` | `CycleKeepsUser` + `CycleKeepsUserWitness` |
| `Cycle.InstrRun`, `StepFacts`, `EntryToReturn` (ProgramRun) | consecutive cycles without the reset | `RunG`, `StepFactsG`, `EntryToReturnG` with `UserCycle` |
| `Cycle.StepSafe`, `StepProg`, `OracleKept`, `StepSplitGivesFacts` (ProgramRunS3) | over `InstrCycle` without the reset | `StepSafeG`, `StepProgG`, `OracleKeptG`, `StepSplitG` |
| theorems `entryToReturn`, `stepSplitGivesFacts` | over the superseded statements | `entryToReturnG`, `stepSplitG` |
| `Cycle.FormAvoids`, `CycleKeepsUser`, `CycleKeepsUserWitness` (ProgramRun, ProgramRunUser) | call conjunct unsatisfiable: `memCallWrites` is in no form's writes and overlaps `cfgLocs` (l6-prove, sve-c) | `FormAvoidsOk P`, `CycleKeepsUserOk`, `CycleKeepsUserOkWitness` (ProgramRunUserOk; `CallOkUnder P`) |
| `Cycle.CycleKeepsUserOk`, `CycleKeepsUserOkWitness` (ProgramRunUserOk) | one `P` both cycle to cycle and at call sites; the exception kinds need call-site facts (Debug.Off, UserCtx, ExecFrame) that are not `cfgLocs`-determined (sve-c, l6-prove, reviewer-2) | `CycleKeepsUserSplit`, `CycleKeepsUserSplitWitness` (ProgramRunUserSplit; `CallOkUnder`, `FormAvoidsOk` unchanged) |
| `Cycle.CycleKeepsUserSplit`, `CycleKeepsUserSplitWitness` (ProgramRunUserSplit) | one list for declared writes and call frames: data forms' `userLocs` contain `PSTATE.EL`, which the call-site context needs framed (l6-prove; D1772.1 E1) | `CycleKeepsUserSplitP` + `CycleKeepsUserSplitPWitness` (`formAvoidsOkP_of_formAvoidsOk`: stronger) |
| `Cycle.CycleKeepsUserSplitP`, `CycleKeepsUserSplitPWitness`, `FormAvoidsOkP` (ProgramRunUserSplitP) | per-step writes half over every carrier; the census footprints (`CensusFpOK`) are for lawful carriers only (l6-prove) | `CycleKeepsUserSplitPL` + `CycleKeepsUserSplitPLWitness` (`formAvoidsOkPL_of_formAvoidsOkP`: stronger) |
| `Release.Export.CardProgress.QuietReq`, `ProgressAt`, `QuietKept`, theorem `quiet_takePending` (CardProgress, main b3f3429ad) | `QuietReq` (all six `take_*` flags false) is unsatisfiable: `cycleDraws` forces them true (reviewer-2 FAIL HIGH); `quiet_takePending` is therefore inapplicable (boss, surge 2026-12-16) | `QuietPend` (GIC/HCR state), `ProgressQuiet`, `QuietPendKept` with a W11 witness (surge, when landed) |
| `Release.Export.SvebM1b.RetReady` (SvebRetStep), theorem `SvebM1b.ret_gpr` (SvebCardKit) | `RetReady`'s profile clause requires every register kept, but profiling writes `CycleAmbient` (PMU on, v2.5b); never shown satisfiable (reviewer-2: DO NOT CITE; boss 2026-12-16) | `SvebM1b.ret_arm`, `ret_gpr_K` (SvebRetArm) |
