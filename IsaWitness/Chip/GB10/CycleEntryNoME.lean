/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.ReleaseFetchBacking
public import IsaWitness.Chip.GB10.SynchronousEntry
public import IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import all IsaWitness.Chip.ReleaseFetchBacking
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Std.UserView
open IsaWitness.Std.Mem IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Kit.Closure.UserOnly IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Chip ArmFull.Register

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

private theorem synchronousEntryConfig (f : Form) (s : State) (ready : UserReady f s)
    (matched : MatchesChipFull gb10 s.regs) : CycleSynchronousEntryConfig s.regs :=
  ⟨gb10_entryLivenessConfig f s ready matched,
    featureAt_of_commonFeature (matchesChip_of_full matched) (by decide),
    featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)⟩

private theorem fetchBacking_for_entry (s : State) (c : Cfg) (backed : ReleaseFetchBacking gb10 s c) :
    FetchPhysicalBacking s c := by
  intro alt present pa attrs nG gp translated
  let before : State := {s with mem := applyUpdate c.ee s.mem alt.update}
  have backing := (releaseRamReadBacking_iff gb10 before 4 pa).1
    ((releaseFetchBacking_iff gb10 s c).1 backed alt present pa attrs nG gp translated)
  exact ⟨fun i inside => noModelWindow_isMMIO_false _ (ramAvoidsModelWindows _ (backing.1 i inside)), backing.2⟩

theorem gb10_fetch_fault_outcome (f : Form) (s : IsaWitness.Std.State) (c : Cfg) (phase : CycleExecReady s)
    (ready : UserReady f s) (matched : MatchesChipFull gb10 s.regs)
    (scope : FetchScope s) (config : cfgAt s s.regs._PC = some c)
    (normal : ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp → attrs.device = false)
    (backed : ReleaseFetchBacking gb10 s c)
    (view : fetchWord? s s.regs._PC = none) :
    ∃ t, (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t :=
  cycleFetch_fault_outcome s c phase (synchronousEntryConfig f s ready matched) scope config normal
    (fetchBacking_for_entry s c backed) view

theorem gb10_fetch_noME (f : Form) (s : IsaWitness.Std.State) (c : Cfg) (phase : CycleExecReady s)
    (ready : UserReady f s) (matched : MatchesChipFull gb10 s.regs)
    (scope : FetchScope s) (config : cfgAt s s.regs._PC = some c)
    (normal : ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp → attrs.device = false)
    (backed : ReleaseFetchBacking gb10 s c) :
    NoME (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s :=
  cycleFetch_noME s c phase (synchronousEntryConfig f s ready matched) scope config normal
    (fetchBacking_for_entry s c backed)

theorem gb10_undefined_epilogue_ready (f : Form) (s : IsaWitness.Std.State)
    (phase : CycleExecReady s) (ready : UserReady f s) (matched : MatchesChipFull gb10 s.regs) :
    CycleEpilogueReady (stateOf (AArch64_UndefinedFault () s)) :=
  cycleUndefined_epilogue_ready f s phase ready (synchronousEntryConfig f s ready matched)

theorem gb10_execHandler_noME (f : Form) (s : IsaWitness.Std.State) (phase : CycleExecReady s) (ready : UserReady f s)
    (matched : MatchesChipFull gb10 s.regs) (enc : __InstrEnc) (w : BitVec 32) (ex : exception) :
    NoME (execHandler enc w ex) s :=
  cycleExecHandler_noME f s phase ready (synchronousEntryConfig f s ready matched) enc w ex

theorem gb10_excEntryNoME {I : IsaWitness.Std.State → Prop}
    (phase : ∀ s, I s → CycleExecReady s)
    (profile : ∀ s, I s → ∃ f, UserReady f s ∧ MatchesChipFull gb10 s.regs)
    (fetchMem : ∀ s, I s → FetchScope s → ∃ c, cfgAt s s.regs._PC = some c ∧
      (∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
        ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp → attrs.device = false) ∧
      ReleaseFetchBacking gb10 s c) :
    ExcEntryNoME I := by
  apply cycleExcEntryNoME phase ?_ ?_
  · intro s start
    obtain ⟨f, ready, matched⟩ := profile s start
    exact ⟨f, ready, synchronousEntryConfig f s ready matched⟩
  · intro s start scope
    obtain ⟨c, config, normal, backing⟩ := fetchMem s start scope
    exact ⟨c, config, normal, fetchBacking_for_entry s c backing⟩

end IsaWitness.Chip.GB10
end
