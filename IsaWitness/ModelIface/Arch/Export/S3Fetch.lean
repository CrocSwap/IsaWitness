/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Fetch.S3FetchDefs
public import IsaWitness.ModelIface.Arch.Fetch.S4MappedDefs
public import IsaWitness.ModelIface.Arch.Exception.S6FramesDefs
public import IsaWitness.ModelIface.Arch.Fetch.S4FramesDefs
public import IsaWitness.ModelIface.Arch.Fetch.S4ExcFramesDefs
public import IsaWitness.ModelIface.Arch.Interface.S3Fetch
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.AbortHandoff
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.EntryAbortRoute
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryLiveness
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryReportRuns
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.AbortTarget
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopAddr
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryIesbObserved
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchControl
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchWord
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.TranslateFault
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntrySecurityState
import IsaWitness.ModelIface.Arch.Exception.Internal.S6Exception
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.MpamIFetch
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Config
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Drive
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames
import IsaWitness.ModelIface.Arch.Fetch.Internal.S4ExcFrames
import IsaWitness.ModelIface.Arch.Fetch.Internal.S3Fetch

public section
/-! [X] (D971): exports `ModelIface.Arch.S3Fetch.Facts`. -/
set_option autoImplicit false

namespace IsaWitness.Export.S3Fetch
open IsaWitness.ModelIface.Arch.S3Fetch
open IsaWitness.ModelIface.Arch.S3FetchKeep
open IsaWitness.ModelIface.Arch.S3FetchScope

private theorem toScopeNS {s : IsaWitness.Std.State} (h : FetchScopeF s) :
    IsaWitness.Std.UserView.FetchScopeNS s :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

private theorem ofScopeNS {s : IsaWitness.Std.State}
    (h : IsaWitness.Std.UserView.FetchScopeNS s) : FetchScopeF s :=
  ⟨h.el0, h.aarch64, h.legal, h.aligned, h.softwareStepOff, h.scope⟩

instance facts
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part0]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.EntryAbortRoute.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryLiveness.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryReportRuns.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortTarget.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.TranslateFault.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntrySecurityState.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.S6Frames.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Drive.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts]
    [IsaWitness.ModelIface.Arch.Fetch.Internal.S4ExcFrames.Facts] :
    IsaWitness.ModelIface.Arch.S3Fetch.Facts where
  s4_fetchInstr_mapped s sc w hw := by
    obtain ⟨t, _, _, _, hrun, _⟩ :=
      IsaWitness.Std.Cycle.Proof.s4_fetchInstr_mapped s (toScopeNS sc) w hw
    exact ⟨t, hrun⟩
  fetchFault_entry_post s u hh hm hs hq sc c hc hf hnu hsy hse hit :=
    fetchFault_entry_post s u hh hm hs hq (toScopeNS sc) c hc hf hnu hsy hse hit
  fetchAlign_entry_post s u hh hm hs hq hu hsy hse hit :=
    fetchAlign_entry_post s u hh hm hs hq hu hsy hse hit
  fetchWord_readWordLE := IsaWitness.Std.Cycle.Proof.fetchWord_readWordLE
  ifetchAcc_access ha := by
    obtain ⟨_, _, _, rfl, _, hfa, _, _⟩ :=
      IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts.ifetchAcc_run ha
    exact hfa
  singleAlt := singleAlt_arch
  faultNoUpdate c m acc va alt k l hm ho hr :=
    faultNoUpdate_arch c m acc va alt k l hm ho (Or.inl hr)
  fetchScopeF_of_same hs sc := ofScopeNS (fetchScopeNS_of_same hs (toScopeNS sc))
  fetchScopeF_pipe s sc := ofScopeNS (fetchScopeNS_pipe s (toScopeNS sc))
  fetchScopeF_it s b sc := ofScopeNS (fetchScopeNS_it s b (toScopeNS sc))
  fetchScopeF_ss s b sc := ofScopeNS (fetchScopeNS_ss s b (toScopeNS sc))
  cfgAt_pref := cfgAt_pref
  fetchWord_pref := fetchWord_pref
  pipeWrite_run := pipeWrite_run
  pipeEdscrStatus := pipeEdscrStatus
  pipeHalted s hh := by
    have h1 := (pipeViewFields s).2.2
    change IsaWitness.Std.Exception.haltedB (IsaWitness.Std.Kit.Closure.WKeep.W
      IsaWitness.ModelIface.Arch.S3FetchScope.pipeReg () s).regs = false
    rw [IsaWitness.Std.Exception.haltedB, h1]
    exact hh
  haltedAt_of_off := haltedAt_of_off_arch
  thisInstrAddr64_run := IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts.thisInstrAddr_run

end IsaWitness.Export.S3Fetch
