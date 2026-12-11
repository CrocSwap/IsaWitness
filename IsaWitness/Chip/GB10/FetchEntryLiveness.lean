/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SynchronousEntry
public import IsaWitness.Std.UserView.Fetch.Internal.FetchEntryLiveness
public import IsaWitness.Std.Arch.Exception.EntryAbortRoute

public section

/-! The routed stage-1 instruction-fetch abort reaches its GB10 architectural exception outcome. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Chip ArmFull.Register

namespace IsaWitness.Chip.GB10

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000

def fetchAbortRoute (onEntry : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit)
    (vaddress : BitVec 64) (fault : FaultRecord) : SailM Unit :=
  UserView.fetchAbortRoute onEntry vaddress fault

theorem fetchAbortRoute_agrees : fetchAbortRoute AArch64_TakeException = AArch64_Abort :=
  UserView.fetchAbortRoute_agrees

theorem gb10_fetchAbort_taken (f : Form) (va : BitVec 64) (fault : FaultRecord) (s entry : State)
    (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (ready : UserReady f s) (chip : MatchesChipFull gb10 s.regs)
    (fetch : fault.access.acctype = .AccessType_IFETCH) (shape : TranslationFaultShape fault)
    (routed : ∀ next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit,
      fetchAbortRoute next va fault s = next el rec ret off entry)
    (ctx : Iesb.EntryCtx el entry) (quiet : CatchQuiet entry) :
    ∃ t, AArch64_Abort va fault s = .error (.User (.Error_ExceptionTaken ())) t :=
  UserView.fetchAbortRoute_taken f va fault s entry el rec ret off ready
    (gb10_entryLivenessConfig f s ready chip) fetch shape routed ctx quiet

end IsaWitness.Chip.GB10

