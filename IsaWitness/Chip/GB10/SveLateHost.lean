/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SveHostTarget
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
public import IsaWitness.Chip.GB10.SveStageOneFrame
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
open IsaWitness.Chip IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- For either sparse word, the host controls survive fetch and SEE.
The abort and the completed cycle both exit at EL2. -/
theorem sve_late_target {w : BitVec 32} {s sF sX z : IsaWitness.Std.State} {c : Translate.Cfg}
    {acc a : AccessDescriptor} {drawn : __InstrEnc × BitVec 32} {see : Int} {va : BitVec 64}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn w)
    (init : s.regs = Ld1bRegistry.regsAt 0x25 4094 (-1) (some 0xab) CntbRegistry.start.regs)
    (matched : MatchesChipFull gb10 s.regs) (ty : a.acctype = .AccessType_SVE)
    (trace : SveAbortTrace va a (Register.SEE.set see sX.regs) z) :
    z.regs.PSTATE.EL = EL2 ∧
      ∀ final, CycleEpilogueReady z → z.regs.__BranchTaken = true →
        userEnd z = .ok () final → final.regs.PSTATE.EL = EL2 := by
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,_,_,inv⟩ := sve_fetch_frame H reach mem
  let u : IsaWitness.Std.State := {sX with regs := Register.SEE.set see sX.regs}
  have live : CycleExecReady u := cycleExecReady_see sX see phase
  have latch : ThisInstrA64 u.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := sX.regs)).1 inv.1.1.2.1.2)
  have on : SimdAccess.el2At u.regs = true := (sve_late_gates H reach init).2.2.2.2.1
  have tge : (Register.HCR_EL2.get sX.regs).getLsbD 27 = true := by
    have e := SveFetchExample.setup_field (fun r => (Register.HCR_EL2.get r).getLsbD 27)
      ⟨fun _ _ => rfl,fun _ => rfl,fun _ _ _ _ => rfl,fun _ _ => rfl⟩ (fun _ => rfl) H reach
    rw [init] at e
    exact e.trans (by decide +kernel)
  have atExec := sve_fetch_match H reach matched
  have mt : MatchesChipFull gb10 u.regs := atExec
  have el := sve_host_target live latch mt on tge ty trace
  exact ⟨el,fun _ ep branch done => (sve_taken_end ep branch done).2.1.trans el⟩

end IsaWitness.Chip.GB10
end
