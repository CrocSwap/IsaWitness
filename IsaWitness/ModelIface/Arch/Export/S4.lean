/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Fetch.S4MappedDefs
public import IsaWitness.ModelIface.Arch.Exception.S6FramesDefs
public import IsaWitness.ModelIface.Arch.Fetch.S4FramesDefs
public import IsaWitness.ModelIface.Arch.Fetch.Receipt.Lo32Defs
public import IsaWitness.ModelIface.Arch.Fetch.S4ExcFramesDefs
public import IsaWitness.Cycle.Interface.S4
import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Mapped
import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Exc
import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Bridge

import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Proofs.HaltedOff
import IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Transport
import IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32
import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Proofs.EntryFrames
import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Proofs.AbortRoute
import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Proofs.Fetch
import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Proofs.FetchIllegalState
import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Proofs.EntryCtx
import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Proofs.FetchAbortCut
import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Proofs.FetchTagsChoice
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryLivenessFetchKind
import IsaWitness.ModelIface.Arch.Fetch.Internal.FetchCongr.Instance
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Arch.Interface.Open.FetchCongr
public import IsaWitness.ModelIface.Arch.Interface.Open.EntryLivenessFetchKind
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames
import IsaWitness.ModelIface.Arch.Fetch.Internal.S4ExcFrames

public section

/-! [X] (D836, Release input) The signed S4 statement (D808 + H5), proved by
`Arch.Fetch.Internal.S4Bridge.s4_fetchInstr_holds` over the fact classes of the S4 chain (the Arch
layer below; Release keeps the non-closed ones as named hypotheses). `S4Frames`, `S4ExcFrames` and
`S4Mapped.Facts` are declared in the chain modules imported publicly here so Release can name them
(C8). Imported only by Release. -/
set_option autoImplicit false

namespace IsaWitness.Export.S4

section
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
open IsaWitness.ModelIface.Arch.Fetch.Internal IsaWitness.ModelIface.Arch.ArchFacts
open IsaWitness.Std.UserView.S4Proofs

/-- D899: `FetchCongr.Open` discharged from `FetchKeep` + landed `IgpCongr`. -/
instance fetchCongrOpen : Fetch.FetchCongr.Open :=
  IsaWitness.Std.UserView.FetchCongrProof.instFetchCongrOpen

/-- D847: `S4Frames.Facts` from its OPEN part plus the proved fields. -/
instance s4FramesFacts [IsaWitness.ModelIface.Step.StepFacts] [Exception.EntryAbortRoute.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    :
    S4Frames.Facts where
  takeException_el0_taken_fetchKind :=
    IsaWitness.Std.Exception.EntryLivenessFetchKindProof.takeException_el0_taken_fetchKind
  exceptionEntry_ctx_of_halted := IsaWitness.Std.UserView.Decode.exceptionEntry_ctx_of_halted
  actualFetchAbortCut := IsaWitness.Std.UserView.actualFetchAbortCut
  checkIllegalState_route := IsaWitness.Std.UserView.checkIllegalState_route
  fetchInstr_illegal_cut := IsaWitness.Std.UserView.fetchInstr_illegal_cut
  fetchInstr_pcAlignment_cut := IsaWitness.Std.UserView.fetchInstr_pcAlignment_cut
  userCtx_cutRegs := IsaWitness.Std.UserView.userCtx_cutRegs
  fetchAbortRoute_agrees := AbortRoute.fetchAbortRoute_agrees
  fetchProducer := IsaWitness.Std.UserView.fetchProducerNS
  fetch_word_and_guarded := IsaWitness.Std.UserView.fetch_word_and_guarded
  haltedAt_of_off := HaltedOff.haltedAt_of_off

/-- D847/D869: `S4ExcFrames.Facts`, every field proved (Lo32 and FetchCongr OPEN). -/
instance s4ExcFramesFacts [IsaWitness.ModelIface.Step.StepFacts]
    [Receipt.Lo32.Open] :
    S4ExcFrames.Facts where
  receipt_transport := IsaWitness.Std.Exception.Iesb.receipt_transport
  entryInertLocs_eq := IsaWitness.Std.Exception.Iesb.entryInertLocs_eq
  fetchEntryFp_restore_cut := EntryFrames.fetchEntryFp_restore_cut
  fetchEntryFp_restore_igp := EntryFrames.fetchEntryFp_restore_igp
  fetchInstr_abort_of_parts := IsaWitness.Std.UserView.fetchInstr_abort_of_parts
  fetchMemory_abort_of_translate := IsaWitness.Std.Translate.Proof.fetchMemory_abort_of_translate
  ifetchKind := IsaWitness.Std.UserView.ifetchKind
  leafBase_abort_inputs := IsaWitness.Std.UserView.leafBase_abort_inputs
  scope_cut := IsaWitness.Std.UserView.scope_cut

end
open IsaWitness.ModelIface.Arch.ArchFacts
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [Exception.Internal.AbortHandoff.Facts.Part0] [Exception.Internal.AbortHandoff.Facts.Part1]
  [Exception.EntryAbortRoute.Facts] [Exception.Internal.EntryLiveness.Facts]
  [Exception.Internal.EntryReportRuns.Facts] [Exception.Internal.AbortTarget.Facts]
  [Translate.Internal.L2.TopAddr.Facts] [Exception.Internal.EntryIesbObserved.Facts]
  [Fetch.FetchControl.Facts] [Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts]
  [IsaWitness.ModelIface.Arch.Fetch.Internal.S4ExcFrames.Facts]
  [Fetch.FetchTransport.Facts] [Exception.Internal.TranslateFault.Facts]
  [Exception.Internal.EntrySecurityState.Facts] [Exception.Internal.S6Frames.Facts]

/-- D879: `S4Mapped.Facts` closed by `S4Proofs.fetch_tagsChoice`. -/
instance s4MappedFacts [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open] :
    IsaWitness.ModelIface.Arch.Fetch.Internal.S4Mapped.Facts where
  fetch_tagsChoice := IsaWitness.Std.UserView.S4Proofs.fetch_tagsChoice

theorem s4_fetchInstr [IsaWitness.ModelIface.Arch.Fetch.Internal.S4Mapped.Facts] :
    IsaWitness.Std.Cycle.s4_fetchInstr_stmt :=
  IsaWitness.Std.Cycle.Proof.s4_fetchInstr_holds

end IsaWitness.Export.S4
