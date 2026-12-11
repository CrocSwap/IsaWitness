/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Fetch.Internal.FetchInstructionOutcome
import all IsaWitness.Std.UserView.Fetch.Internal.FetchInstructionOutcome
import all IsaWitness.Std.UserView.Fetch.Internal.FetchInstructionRead
import all IsaWitness.Std.UserView.Fetch.Internal.FetchOutcome
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePrefix
import all IsaWitness.Std.Base.Readiness.Cycle
import all IsaWitness.Std.UserView.Fetch.Internal.FetchTranslateObservation
import all IsaWitness.Std.UserView.Fetch.Internal.FetchReadGuards
public import IsaWitness.Std.UserView.Fetch.Internal.CycleFetchWord
import all IsaWitness.Std.UserView.Fetch.Internal.CycleFetchWord
import all IsaWitness.Std.UserView.Cycle.Internal.CycleStmt
import all IsaWitness.Std.UserView.Cycle.Internal.CycleProof
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePollObserved
import all IsaWitness.Std.Arch.Exception.Internal.EntryInterruptLevel
import IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
import IsaWitness.Std.UserView.Fetch.Internal.FetchDebugQueries

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Exception.SvcDecode
open IsaWitness.Std.UserView.Decode.CacheQuery IsaWitness.Std.Exception.Drive
namespace IsaWitness.Std.UserView

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4000000

private theorem guardAfterPrefix {s t : State} {v : __InstrEnc × BitVec 32}
    (zero : EdesrZero s.regs) (ran : userPrefix s = .ok v t) :
    fetchGuards t = fetchGuards s := by
  rw [CyclePrefix.userPrefix_state zero ran]
  have views := CyclePrefix.pipeViewFields s
  simp only [fetchGuards, entryLevelControls, views.1, haltedB, views.2.2]
  rfl

theorem cycleA64Word_of_liveUserCycle {real : Type} [SailReal real] {start final : State}
    (off : Debug.Off start) (width : start.regs.PSTATE.nRW = 0#1)
    (zero : EdesrZero start.regs) (notReset : BttNotReset start.regs)
    (noTx : featureAt start.regs .FEAT_TME = false ∨ start.regs.TSTATE.depth = 0)
    (live : (__TopLevel (real := real) () : SailM Unit) start = .ok () final)
    (userFinal : final.regs.PSTATE.EL = EL0) :
    ∃ word, cycleA64Word start = some word := by
  refine cycleA64Word_of_live_with_fetchErrors off width zero notReset noTx ?_ live userFinal
  intro req checked drawn prepared err stopped poll pre failed
  have guards : ReadyAt start := ⟨width, haltedAt_of_off off,
    Decode.catchQuiet_of_off start start off ⟨rfl, rfl, rfl, rfl⟩, noTx⟩
  have same := takePending_false_same width poll
  have zeroChecked : EdesrZero checked.regs := same.1.symm ▸ zero
  have afterPrefix := guardAfterPrefix zeroChecked pre
  have samePoll : fetchGuards checked = fetchGuards start :=
    congrArg (fun regs => fetchGuards {start with regs := regs}) same.1
  have afterGuards := afterPrefix.trans samePoll
  have preparedA64 := (noActiveReady_of_fetchGuards afterGuards guards).1
  have address := userFetchAddr_run prepared preparedA64
  let atFetch : State :=
    {prepared with regs := {prepared.regs with ShouldAdvanceIT := false, ShouldAdvanceSS := true}}
  have actual : __FetchInstr prepared.regs._PC atFetch = .error (.User err) stopped := by
    simpa only [IsaWitness.Std.Regime.bind_okS address] using failed
  have atFetchGuards : fetchGuards atFetch = fetchGuards start := afterGuards
  have effects := a64Fetch_outcome prepared.regs._PC (noActiveReady_of_fetchGuards atFetchGuards guards)
    (fun addr acc before atBefore ifetch tags txAccess => by
      have frame := atBefore.trans atFetchGuards
      exact instructionReadOutcome addr acc tags txAccess
        (noActiveReady_of_fetchGuards frame guards)
        ((congrArg (fun fields => fields.2.2.2) frame).trans off.speIdle)
        (fun cut afterWalk =>
          let whole := afterWalk.trans frame
          instructionTranslateSteady addr acc true 4 cut ifetch
            ((congrArg (fun fields => fields.2.1) whole).trans (hdeZero_of_off start off))
            ((congrArg (fun fields => fields.2.2.1) whole).trans off.mdscr.2)))
  simpa only [FetchOutcome, actual] using effects


end IsaWitness.Std.UserView
end
