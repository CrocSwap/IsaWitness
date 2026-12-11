/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.Discharge
public import IsaWitness.Std.UserView.Entry.Internal.SynchronousEntry
import IsaWitness.Std.Arch.Exception.Internal.AbortHandoff
import IsaWitness.Std.Arch.Exception.Internal.UndefEntry
import IsaWitness.Std.Arch.Exception.Feat
import IsaWitness.Std.Arch.Exception.Internal.EntrySecurityState
import IsaWitness.Std.Arch.Exception.Internal.EntryProfileOwner
public import IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import IsaWitness.Std.Kit.Tools.ProjectionFrame

public section

/-! The GB10 SVC and undefined-instruction callers reach the architectural exception outcome. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Chip IsaWitness.Chip.GB10 ArmFull.Register

namespace IsaWitness.Chip.GB10

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false

def supervisorCallRoute {α : Type}
    (onEntry : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM α) (immediate : BitVec 16) : SailM α :=
  UserView.supervisorCallRoute onEntry immediate

def undefinedFaultRoute (onEntry : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit)
    (argument : Unit) : SailM Unit :=
  UserView.undefinedFaultRoute onEntry argument

theorem supervisorCallRoute_agrees : supervisorCallRoute AArch64_TakeException = AArch64_CallSupervisor :=
  UserView.supervisorCallRoute_agrees

theorem undefinedFaultRoute_agrees : undefinedFaultRoute AArch64_TakeException = AArch64_UndefinedFault :=
  UserView.undefinedFaultRoute_agrees

/-- The full GB10 profile and the existing user-ready fields supply the entry implementation facts. -/
theorem gb10_entryLivenessConfig (f : Form) (s : State)
    (ready : UserReady f s) (chip : MatchesChipFull gb10 s.regs) : EntryLivenessConfig s.regs := by
  have mach := matchesChip_of_full chip
  refine EntryLivenessConfig.intro ready.aa64el0 ?_ ready.noAArch32Above ?_ ?_ ?_ ?_ ?_ ready.implementationParameters
  · exact featureAt_of_commonFeature mach (show gb10.commonFeature .FEAT_AA32EL0 = some false by decide)
  · exact featureAt_of_allCores mach gb10_no_sme
  · exact featureAt_of_commonFeature mach gb10_no_rme
  · exact featureAt_of_commonFeature mach (show gb10.commonFeature .FEAT_PFAR = some false by decide)
  · exact featureAt_of_commonFeature mach (show gb10.commonFeature .FEAT_BRBE = some false by decide)
  · exact gb10_no_gcs chip

theorem gb10_supervisorCall_taken (f : Form) (imm : BitVec 16) (s entry : State)
    (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (ready : UserReady f s) (chip : MatchesChipFull gb10 s.regs)
    (enc : UserView.ThisInstrA64 s.regs)
    (routed : ∀ next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit,
      supervisorCallRoute next imm s = next el rec ret off entry)
    (ctx : Iesb.EntryCtx el entry) (quiet : CatchQuiet entry) :
    ∃ t, AArch64_CallSupervisor imm s = .error (.User (.Error_ExceptionTaken ())) t :=
  UserView.supervisorCallRoute_taken f imm s entry el rec ret off ready (gb10_entryLivenessConfig f s ready chip) enc routed ctx quiet

theorem gb10_undefinedFault_taken (f : Form) (s entry : State)
    (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (ready : UserReady f s) (chip : MatchesChipFull gb10 s.regs)
    (routed : ∀ next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit,
      undefinedFaultRoute next () s = next el rec ret off entry)
    (ctx : Iesb.EntryCtx el entry) (quiet : CatchQuiet entry) :
    ∃ t, AArch64_UndefinedFault () s = .error (.User (.Error_ExceptionTaken ())) t :=
  UserView.undefinedFaultRoute_taken f s entry el rec ret off ready (gb10_entryLivenessConfig f s ready chip) routed ctx quiet

end IsaWitness.Chip.GB10

