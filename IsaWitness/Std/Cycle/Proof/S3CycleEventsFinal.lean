/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3CycleEvents
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FetchND.Top
import all IsaWitness.Std.Cycle.Proof.S3CycleEvents

/-!
# A49: the cycle's explicit-data trace, with the fetch closed (census A49, decision 277)

`FetchNoDataEvents` (the A49(b) interface of `S3CycleEvents`) is proved by burn-5's
`Leak.FetchND.fetchNoDataEvents_core`. With it, the instruction-path and fetch-entry cycle-trace theorems of
`S3CycleEvents` hold without the interface hypothesis: from a cycle start under `S3HypBase` in the EL2&0 regime, the
cycle's explicit-data trace is the decode-execute segment's (instruction path), or empty (the fetch raises).
-/

namespace IsaWitness.Std.Cycle.Proof

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.UserView IsaWitness.Std.UserView.CyclePrefix

set_option autoImplicit false

@[expose] public section

/-- **A49(b), PROVED**: the cycle's instruction fetch appends no explicit-data event (burn-5). -/
theorem fetchNoDataEvents : FetchNoDataEvents :=
  fun inv s c acc h hreg s4 drawn hr => Leak.FetchND.fetchNoDataEvents_core inv s c acc h hreg s4 drawn hr

/-- **A49, instruction path**: `cycle_dataTrace_instr` with the fetch closed. -/
theorem cycle_dataTrace_instr' (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg)
    (acc : AccessDescriptor) (H : S3HypBase inv s c acc)
    (hreg : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) {s4 sF sX sD t : State}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} (hreach : ReachFetch s s4 drawn)
    (hF : (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 = .ok (.__A64, w) sF)
    (hmid : userMid .__A64 w sF = .ok () sX)
    (hDE : Leak.EventsPrefix sX sD)
    (hRet : Leak.EventsPrefix sD t ∧ Leak.dataVATraceV2 (Leak.eventDelta sD t) = []) :
    Leak.EventsPrefix s t ∧ Leak.dataVATraceV2 (Leak.eventDelta s t) = Leak.dataVATraceV2 (Leak.eventDelta sX sD) :=
  cycle_dataTrace_instr fetchNoDataEvents inv s c acc H hreg hreach hF hmid hDE hRet

/-- **A49, fetch entry**: `cycle_dataTrace_fetchEntry` with the fetch closed (the empty-trace side of the
PendingStep `n = 0` cut, decision 267). -/
theorem cycle_dataTrace_fetchEntry' (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg)
    (acc : AccessDescriptor) (H : S3HypBase inv s c acc)
    (hreg : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) {s4 tE t : State}
    {drawn : __InstrEnc × BitVec 32} {e : Sail.Error ArmFull.exception} (hreach : ReachFetch s s4 drawn)
    (hF : (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 = .error e tE)
    (hEnd : Leak.EventsPrefix tE t ∧ Leak.dataVATraceV2 (Leak.eventDelta tE t) = []) :
    Leak.EventsPrefix s t ∧ Leak.dataVATraceV2 (Leak.eventDelta s t) = [] :=
  cycle_dataTrace_fetchEntry fetchNoDataEvents inv s c acc H hreg hreach hF hEnd

end

end IsaWitness.Std.Cycle.Proof
