/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SveDataEsr
import all IsaWitness.Chip.GB10.SveAbortTrace
import all IsaWitness.Chip.GB10.SveAbortWnr
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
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

/-- SVE byte fault entry reports EC 0x24 and the direction supplied by the fault. -/
theorem sve_abort_esr (va : BitVec 64) (fault : FaultRecord) (s : State)
    (phase : CycleExecReady s) (shape : TranslationFaultShape fault)
    (hSve : fault.access.acctype = .AccessType_SVE) (hNoAtomic : fault.access.atomicop = false)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    ∃ final, AArch64_Abort va fault s = .error (.User (.Error_ExceptionTaken ())) final ∧
      ((Release.Boundary.entryEsr final).toNat >>> 26) % 64 = 0x24 ∧
      (Release.Boundary.entryEsr final).getLsbD 6 = fault.write := by
  have user := ((cycleExecReady_iff _).1 phase).1.user
  have core := matchesChip_of_full matched
  have nv2 : featureAt s.regs .FEAT_NV2 = false := featureAt_of_commonFeature core (f := .FEAT_NV2) (by decide)
  have pfar : featureAt s.regs .FEAT_PFAR = false := featureAt_of_commonFeature core (f := .FEAT_PFAR) (by decide)
  obtain ⟨_, beforeHook, ⟨record, kind, noPa, _, wnr, rfl⟩, same, exactRun⟩ :=
    sve_abort_wnr va fault s user shape hSve hNoAtomic nv2 pfar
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
  have live := Decode.cycleExecReady_sameRegs regs phase
  obtain ⟨ec,bit⟩ := sve_data_esr receipt levels ((cycleExecReady_iff _).1 live).1.user encoding kind
  exact ⟨after,exactRun.trans ((bind_okS log).trans step),ec,bit.trans wnr⟩

end IsaWitness.Chip.GB10
end
