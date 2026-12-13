/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.Arch.Interface.Exception.Drive
public import ArmFull
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10 `IsaWitness.Std.Arch.Debug.Defs.OffStmt` that ArchFacts
statements
mention, verbatim; split out by splitArchDefs.py. The theorems stay in `Arch` beside them. -/

namespace IsaWitness.Std.Debug
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception.Drive (Keeps Same)
open ArmFull.Register (SPESampleInFlight PMCR_EL0 MDCR_EL2 PMUEventAccumulator __last_branch_valid
    EDECR MDSCR_EL1)
set_option autoImplicit false
/-- `x` from `s` returns `v`, keeps memory, tags, events and `choiceState`, and changes no register
outside
`CycleAmbient`, the one footprint shared by the cycle factoring and the debug/profiling-off frames
(copying the
`CycleAmbient` locations of `s` back into the final registers gives `s.regs`). -/
@[expose] def Quiet {α : Type} (x : SailM α) (s : State) (v : α) : Prop :=
  ∃ t : State, x s = .ok v t ∧ t.mem = s.mem ∧ t.tags = s.tags ∧ t.events = s.events ∧
    t.choiceState = s.choiceState ∧ Footprint.restore CycleAmbient s.regs t.regs = s.regs

/-- User-level AArch64 context: EL0 in AArch64 state, and no Exception level above EL0 implements
AArch32 (the
`el0`, `aarch64`, `noAArch32Above` and `securityEncoding` fields of `UserReady`). Statement
correction (boss-approved): O1 first had only
"AArch32 EL3 implies AArch64 EL3", which leaves `SPESetDataVirtualAddress` failing the model
assertions of
`EffectiveTBI` (03-v8_base.sail:6082 and :4096) in AArch32 state at EL0 and at an unimplemented EL2.
The premise
constrains the machine state the model actually reads. The security-state encoding (second
correction, for O3)
excludes `CheckExceptionCatch`'s `Unreachable ()` (03-v8_base.sail:4096: FEAT_RME without FEAT_SEL2
and
SCR_EL3.NSE:NS = 00). -/
structure UserCtx (s : State) : Prop where
  el0 : s.regs.PSTATE.EL = 0#2
  aarch64 : s.regs.PSTATE.nRW = 0#1
  noAArch32Above : featureAt s.regs .FEAT_AA32EL1 = false ∧ featureAt s.regs .FEAT_AA32EL2 = false ∧
    featureAt s.regs .FEAT_AA32EL3 = false
  securityEncoding : SecurityEncodingValid s.regs
  /-- (pmuOff removal, boss-approved) EL0 implements AArch64, and at most 31 PMU event counters are
  implemented:
  with the counters enabled `PMUEvent` runs one accumulator update per counter, which asserts
  AArch64 and a counter
  index below 31. Both are `UserReady` fields (`aa64el0`, `census.pmuCounters`). -/
  aa64el0 : featureAt s.regs .FEAT_AA64EL0 = true
  pmuCounters : PmuCountersWellFormed s.regs

/-- O2 (cycle factorization): with the units off, the SPE pre- and post-execution hooks are quiet.
  -/
@[expose] def SpeHooksOffStmt : Prop :=
  ∀ s : State, Off s → Quiet (SPEPreExecution ()) s () ∧ Quiet (SPEPostExecution ()) s ()

end IsaWitness.Std.Debug
