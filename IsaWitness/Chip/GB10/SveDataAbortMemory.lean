/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import all IsaWitness.Chip.GB10.SveAbortTrace
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesb
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesbObserved
import all IsaWitness.Std.Arch.Exception.Internal.Entry
public import IsaWitness.Chip.GB10.MemoryExceptionEntry
public import IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly

import all IsaWitness.Chip.GB10.MemoryExceptionEntry
import IsaWitness.Std.UserView.Agreement.Internal.CycleReads
import IsaWitness.Std.Arch.Exception.SpAlignEntry
import IsaWitness.Std.Arch.Exception.Internal.AbortHandoff
public import IsaWitness.Std.Arch.Exception.Internal.EntryIesbObserved

import IsaWitness.Std.UserView.Decode.Handoff.Internal.TakeException

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem gb10_dataAbort_memory (va : BitVec 64) (fault : FaultRecord) (s : State)
    (phase : CycleExecReady s) (shape : TranslationFaultShape fault)
    (data : (fault.access.acctype == .AccessType_IFETCH) = false)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    ∃ final, AArch64_Abort va fault s = .error (.User (.Error_ExceptionTaken ())) final ∧
      final.mem = s.mem ∧ final.tags = s.tags := by
  have user := ((cycleExecReady_iff _).1 phase).1.user
  have core := matchesChip_of_full matched
  have nv2 : featureAt s.regs .FEAT_NV2 = false := featureAt_of_commonFeature core (f := .FEAT_NV2) (by decide)
  have pfar : featureAt s.regs .FEAT_PFAR = false := featureAt_of_commonFeature core (f := .FEAT_PFAR) (by decide)
  obtain ⟨_, beforeHook, ⟨record, kind, noPa, rfl⟩, same, exactRun⟩ :=
    dataAbort_handoff_with_record va fault s user shape data nv2 pfar
  let recorded : State := {beforeHook with events := beforeHook.events.push (.takeException (some fault))}
  have log : take_exception (some fault) beforeHook = .ok () recorded := rfl
  have regs : recorded.regs = s.regs := same.1
  have encoding : ThisInstrA64 recorded.regs := regs.symm ▸ latch
  have recordReady : EntryLivenessRecord recorded.regs record :=
    EntryLivenessRecord.intro ((entryLivenessKind_iff _).2
      (.inl (.inr (.inr (.inr (.inr (.inr (.inl kind)))))))) (fun _ => encoding.not_t16) noPa
  obtain ⟨after,actual,levels,hEl,receipt⟩ := memoryFaultEntry_trace s recorded regs phase matched record recordReady
  have step := actual
  rw [← el0DataAbortTarget_eq] at step
  obtain ⟨_,_,_,_,_,_,_,_,_,mem,tags⟩ := receipt
  exact ⟨after,exactRun.trans ((bind_okS log).trans step),mem.trans same.2.1,tags.trans same.2.2.1⟩

end IsaWitness.Chip.GB10
end
