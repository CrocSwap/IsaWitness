module
public import IsaWitness.Std.Base.Schema
public import IsaWitness.Std.Arch.Exception.Defs.Drive

/-! Definitions of `IsaWitness.Std.Arch.Debug.Internal.OffStmt` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Debug.Internal.OffStmt`). -/

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception.Drive (Keeps Same)
open ArmFull.Register (SPESampleInFlight PMCR_EL0 MDCR_EL2 PMUEventAccumulator __last_branch_valid EDECR MDSCR_EL1)

namespace IsaWitness.Std.Debug
set_option autoImplicit false

/-- `q` returns `v` and keeps registers, memory, tags and events from every state that agrees with `s` on
them. -/
@[expose] def Answers {α : Type} (q : SailM α) (s : State) (v : α) : Prop := ∀ t, Same s t → Keeps q t v

/-- No halting is configured at `s`, from the debug controls alone (no authentication signal such as DBGEN):
every halt site of the model outside the debug-register accessors is gated by one of these controls.
* `EDSCR.HDE = 0`: breakpoint/watchpoint halts (`HaltOnBreakpointOrWatchpoint`); `HLT` is undefined.
* `EDSCR.TDA = 0`: no halt on software access to debug registers.
* `EDSCR.STATUS` is a non-debug state (1 or 2): the PE is not halted (`Halted`).
* `EDECCR = 0`: no exception catch (`CheckExceptionCatch`).
* `EDECR.RCE = 0`, `EDECR.OSUCE = 0`, `EDECR.SS = 0`, `EDECR.PME = 0`: no reset catch, OS-unlock catch, halting
  step, or PMU-overflow halt. -/
structure NoHaltConfig (s : State) : Prop where
  edscr : ∃ w, Answers (EDSCR_read ()) s w ∧ _get_EDSCR_Type_HDE w = 0#1 ∧ _get_EDSCR_Type_TDA w = 0#1 ∧
    (_get_EDSCR_Type_STATUS w = 1#6 ∨ _get_EDSCR_Type_STATUS w = 2#6)
  edeccr : Answers (EDECCR_read ()) s 0#32
  edecr : _get_EDECR_Type_RCE ((EDECR).get s.regs) = 0#1 ∧ _get_EDECR_Type_OSUCE ((EDECR).get s.regs) = 0#1 ∧
    _get_EDECR_Type_SS ((EDECR).get s.regs) = 0#1 ∧ _get_EDECR_Type_PME ((EDECR).get s.regs) = 0#1

/-- The debug and profiling units are off at `s`, from configuration only: debug and profiling controls and
enable registers, never an external authentication signal. -/
structure Off (s : State) : Prop where
  /-- Software step and breakpoint/watchpoint debug exceptions are disabled in `MDSCR_EL1`. Every AArch64 debug
  exception site tests one of these bits together with the routing query `AArch64_GenerateDebugExceptions`:
  `AArch64_CheckDebug` (breakpoints, watchpoints) tests MDE, `CheckSoftwareStep` and the exception-return step setup
  test SS; vector catch is AArch32-only. Statement correction (boss/Doug-approved): a former `debugQuiet` field
  required the routing query itself to answer `false`, which it does not at nonsecure EL0 on GB10 (routing to EL1 is
  permitted there), so `Off` was uninhabited; `Chip.GB10.gb10_off_inhabited` now exhibits an inhabitant. -/
  mdscr : _get_MDSCR_EL1_Type_SS ((MDSCR_EL1).get s.regs) = 0#1 ∧ _get_MDSCR_EL1_Type_MDE ((MDSCR_EL1).get s.regs) = 0#1
  /-- No halting is configured, and the PE is not halted. -/
  noHalt : NoHaltConfig s
  /-- Statistical Profiling is disabled at the current level and no sample is in flight. -/
  speOff : Answers (StatisticalProfilingEnabled ()) s false
  speIdle : (SPESampleInFlight).get s.regs = false
  /-- Branch recording is not allowed at the current level. -/
  brbeOff : Answers (BranchRecordAllowed s.regs.PSTATE.EL) s false
  -- Statement correction (Doug, 2026-12-04 23:16Z): no PMU-off field. PMU counter updates are effects EL0 cannot
  -- see; they are in the write set (`CycleAmbient`, v2.5b), and `PMUEvent` is quiet with the counters enabled.

/-- `x` from `s` returns `v`, keeps memory, tags, events and `choiceState`, and changes no register outside
`CycleAmbient`, the one footprint shared by the cycle factoring and the debug/profiling-off frames (copying the
`CycleAmbient` locations of `s` back into the final registers gives `s.regs`). -/
@[expose] def Quiet {α : Type} (x : SailM α) (s : State) (v : α) : Prop :=
  ∃ t : State, x s = .ok v t ∧ t.mem = s.mem ∧ t.tags = s.tags ∧ t.events = s.events ∧
    t.choiceState = s.choiceState ∧ Footprint.restore CycleAmbient s.regs t.regs = s.regs

/-- User-level AArch64 context: EL0 in AArch64 state, and no Exception level above EL0 implements AArch32 (the
`el0`, `aarch64`, `noAArch32Above` and `securityEncoding` fields of `UserReady`). Statement correction (boss-approved): O1 first had only
"AArch32 EL3 implies AArch64 EL3", which leaves `SPESetDataVirtualAddress` failing the model assertions of
`EffectiveTBI` (03-v8_base.sail:6082 and :4096) in AArch32 state at EL0 and at an unimplemented EL2. The premise
constrains the machine state the model actually reads. The security-state encoding (second correction, for O3)
excludes `CheckExceptionCatch`'s `Unreachable ()` (03-v8_base.sail:4096: FEAT_RME without FEAT_SEL2 and
SCR_EL3.NSE:NS = 00). -/
structure UserCtx (s : State) : Prop where
  el0 : s.regs.PSTATE.EL = 0#2
  aarch64 : s.regs.PSTATE.nRW = 0#1
  noAArch32Above : featureAt s.regs .FEAT_AA32EL1 = false ∧ featureAt s.regs .FEAT_AA32EL2 = false ∧
    featureAt s.regs .FEAT_AA32EL3 = false
  securityEncoding : SecurityEncodingValid s.regs
  /-- (pmuOff removal, boss-approved) EL0 implements AArch64, and at most 31 PMU event counters are implemented:
  with the counters enabled `PMUEvent` runs one accumulator update per counter, which asserts AArch64 and a counter
  index below 31. Both are `UserReady` fields (`aa64el0`, `census.pmuCounters`). -/
  aa64el0 : featureAt s.regs .FEAT_AA64EL0 = true
  pmuCounters : PmuCountersWellFormed s.regs

/-- O1 (per-form liftability): with the units off, in a user-level AArch64 context, a profiling call of the step
schema is quiet. -/
@[expose] def ProfileOffStmt : Prop :=
  ∀ (s : State) (op : ProfOp), Off s → UserCtx s → Quiet op.run s ()

/-- O2 (cycle factorization): with the units off, the SPE pre- and post-execution hooks are quiet. -/
@[expose] def SpeHooksOffStmt : Prop :=
  ∀ s : State, Off s → Quiet (SPEPreExecution ()) s () ∧ Quiet (SPEPostExecution ()) s ()

/-- O3: with the units off, in a user-level AArch64 context, the exception catch check is quiet. -/
@[expose] def CatchOffStmt : Prop :=
  ∀ s : State, Off s → UserCtx s → Quiet (CheckExceptionCatch true) s ()

end IsaWitness.Std.Debug
