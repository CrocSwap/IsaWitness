/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK.Defs
public import IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK.Defs
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Cycle.Internal.CycleEpilogue
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesb

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof IsaWitness.Std.Regime
open IsaWitness.Std.SimdAccess
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

/-- Epilogue readiness reads only registers. The auxiliary receipt uses the entry
memory and tags, allowing the real walk to have updated its descriptors. -/
public theorem sve_taken_epilogue {s t : State} (hp : CycleExecReady s)
    (enable : el2At s.regs = true) (h : ExcTakenDone [] s t) : CycleEpilogueReady t := by
  obtain ⟨_,⟨el,rec,ret,off,target,_,_,receipt,_⟩,_⟩ := h
  obtain ⟨q,d,reads,elr,spsr,ps,pc,esr,fp,_⟩ := receipt
  let u := {t with mem := s.mem, tags := s.tags}
  have r : Exception.Iesb.Receipt Exception.Iesb.entrySub el rec ret off s u := by
    refine ⟨q,d,reads,elr,spsr,ps,pc,esr,?_,rfl,rfl⟩
    simpa only [List.append_nil] using fp
  obtain ⟨ready,cfg⟩ := (cycleExecReady_iff s).1 hp
  have e := entry_epilogue_ready_at r target cfg.1 cfg.2.1 cfg.2.2 ready.user.noAArch32Above
    ready.user.aa64el0 (fun _ => enable) ready.off.mdscr.1 ready.off.speIdle
  exact e

end IsaWitness.Chip.GB10
