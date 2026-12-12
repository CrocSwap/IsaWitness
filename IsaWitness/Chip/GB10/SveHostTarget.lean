/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SveAbortTrace
public import IsaWitness.Chip.GB10.SveTakenEnd
public import IsaWitness.Chip.GB10.SveLateFinish
import all IsaWitness.Chip.GB10.SveAbortTrace
import all IsaWitness.Chip.GB10.SveFetchRegisters
import all IsaWitness.Std.Cycle.Proof.S3ExcCalls
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.CntbRegistryReady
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
set_option maxHeartbeats 2000000

/-- A byte abort in an EL2 host configuration routes to EL2. -/
theorem sve_host_target {va : BitVec 64} {acc : AccessDescriptor} {s z : IsaWitness.Std.State}
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (enabled : SimdAccess.el2At s.regs = true) (tge : (Register.HCR_EL2.get s.regs).getLsbD 27 = true)
    (ty : acc.acctype = .AccessType_SVE) (trace : SveAbortTrace va acc s.regs z) :
    z.regs.PSTATE.EL = EL2 := by
  obtain ⟨fault,b,_,_,_,_,br,shape,access,ran,_⟩ := trace
  have live := Decode.cycleExecReady_sameRegs br phase
  have data : (fault.access.acctype == .AccessType_IFETCH) = false := by rw [access,ty]; rfl
  have mt : MatchesChipFull gb10 b.regs := by rw [br]; exact matched
  have enc : ThisInstrA64 b.regs := by rw [br]; exact latch
  have user := ((cycleExecReady_iff _).1 live).1.user
  have core := matchesChip_of_full mt
  have nv2 : featureAt b.regs .FEAT_NV2 = false := featureAt_of_commonFeature core (f := .FEAT_NV2) (by decide)
  have pfar : featureAt b.regs .FEAT_PFAR = false := featureAt_of_commonFeature core (f := .FEAT_PFAR) (by decide)
  obtain ⟨_, beforeHook, ⟨record, kind, noPa, rfl⟩, same, exactRun⟩ :=
    dataAbort_handoff_with_record va fault b user shape data nv2 pfar
  let recorded : IsaWitness.Std.State := {beforeHook with events := beforeHook.events.push (.takeException (some fault))}
  have log : take_exception (some fault) beforeHook = .ok () recorded := rfl
  have regs : recorded.regs = b.regs := same.1
  have encoding : ThisInstrA64 recorded.regs := regs.symm ▸ enc
  have recordReady : EntryLivenessRecord recorded.regs record :=
    EntryLivenessRecord.intro ((entryLivenessKind_iff _).2
      (.inl (.inr (.inr (.inr (.inr (.inr (.inl kind)))))))) (fun _ => encoding.not_t16) noPa
  obtain ⟨after,actual,levels,hEl,receipt⟩ := memoryFaultEntry_trace b recorded regs live mt record recordReady
  have step := actual
  rw [← el0DataAbortTarget_eq] at step
  have actualRun : AArch64_Abort va fault b = .error (.User (.Error_ExceptionTaken ())) after :=
    exactRun.trans ((bind_okS log).trans step)
  have eq : z = after := by
    have e := ran.symm.trans actualRun
    injection e
  rw [eq]
  have on := Cycle.Proof.el2Enabled_of_el2At user (by rw [br]; exact enabled)
  simpa only [undefTarget_eq,on,br,tge,Bool.and_self,ite_true] using hEl

end IsaWitness.Chip.GB10
end
