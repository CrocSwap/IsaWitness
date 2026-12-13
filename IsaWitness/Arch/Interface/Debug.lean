/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public section
noncomputable section

/-! Signed text (vocabulary.lean.txt, section IsaWitness.Std.Arch.Debug.Defs.OffStmt); body verbatim
  (D593). Re-rooted per NAMEMAP (D591/D592). -/

namespace IsaWitness.Std.Debug
open IsaWitness.ModelIface.Model.Register (SPESampleInFlight PMCR_EL0 MDCR_EL2 PMUEventAccumulator
    __last_branch_valid EDECR MDSCR_EL1)
open IsaWitness.Std.Exception.Drive (Keeps Same)
open IsaWitness.ModelIface.Model

/-- `q` returns `v` and keeps registers, memory, tags and events from every state that agrees with
`s` on
them. -/
@[expose] def Answers {α : Type} (q : SailM α) (s : State) (v : α) : Prop := ∀ t, Same s t → Keeps q
    t v

/-- No halting is configured at `s`, from the debug controls alone (no authentication signal such as
DBGEN):
every halt site of the model outside the debug-register accessors is gated by one of these controls.
* `EDSCR.HDE = 0`: breakpoint/watchpoint halts (`HaltOnBreakpointOrWatchpoint`); `HLT` is undefined.
* `EDSCR.TDA = 0`: no halt on software access to debug registers.
* `EDSCR.STATUS` is a non-debug state (1 or 2): the PE is not halted (`Halted`).
* `EDECCR = 0`: no exception catch (`CheckExceptionCatch`).
* `EDECR.RCE = 0`, `EDECR.OSUCE = 0`, `EDECR.SS = 0`, `EDECR.PME = 0`: no reset catch, OS-unlock
catch, halting
  step, or PMU-overflow halt. -/
structure NoHaltConfig (s : State) : Prop where
  edscr : ∃ w, Answers (EDSCR_read ()) s w ∧ _get_EDSCR_Type_HDE w = 0#1 ∧ _get_EDSCR_Type_TDA w =
      0#1 ∧
    (_get_EDSCR_Type_STATUS w = 1#6 ∨ _get_EDSCR_Type_STATUS w = 2#6)
  edeccr : Answers (EDECCR_read ()) s 0#32
  edecr : _get_EDECR_Type_RCE ((EDECR).get s.regs) = 0#1 ∧ _get_EDECR_Type_OSUCE ((EDECR).get
      s.regs) = 0#1 ∧
    _get_EDECR_Type_SS ((EDECR).get s.regs) = 0#1 ∧ _get_EDECR_Type_PME ((EDECR).get s.regs) = 0#1

/-- The debug and profiling units are off at `s`, from configuration only: debug and profiling
controls and
enable registers, never an external authentication signal. -/
structure Off (s : State) : Prop where
  /-- Software step and breakpoint/watchpoint debug exceptions are disabled in `MDSCR_EL1`. Every
  AArch64 debug
  exception site tests one of these bits together with the routing query
  `AArch64_GenerateDebugExceptions`:
  `AArch64_CheckDebug` (breakpoints, watchpoints) tests MDE, `CheckSoftwareStep` and the
  exception-return step setup
  test SS; vector catch is AArch32-only. Statement correction (boss/Doug-approved): a former
  `debugQuiet` field
  required the routing query itself to answer `false`, which it does not at nonsecure EL0 on GB10
  (routing to EL1 is
  permitted there), so `Off` was uninhabited; `Chip.GB10.gb10_off_inhabited` now exhibits an
  inhabitant. -/
  mdscr : _get_MDSCR_EL1_Type_SS ((MDSCR_EL1).get s.regs) = 0#1 ∧ _get_MDSCR_EL1_Type_MDE
      ((MDSCR_EL1).get s.regs) = 0#1
  /-- No halting is configured, and the PE is not halted. -/
  noHalt : NoHaltConfig s
  /-- Statistical Profiling is disabled at the current level and no sample is in flight. -/
  speOff : Answers (StatisticalProfilingEnabled ()) s false
  speIdle : (SPESampleInFlight).get s.regs = false
  /-- Branch recording is not allowed at the current level. -/
  brbeOff : Answers (BranchRecordAllowed s.regs.PSTATE.EL) s false
  -- Statement correction (Doug, 2026-12-04 23:16Z): no PMU-off field. PMU counter updates are
  -- effects EL0 cannot
  -- see; they are in the write set (`CycleAmbient`, v2.5b), and `PMUEvent` is quiet with the
  -- counters enabled.


end IsaWitness.Std.Debug
