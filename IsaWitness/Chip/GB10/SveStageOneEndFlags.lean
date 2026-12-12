/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTakenReady
public import IsaWitness.Chip.GB10.SveUndefinedTrace
import all IsaWitness.Chip.GB10.SveRetiredFlags
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesb
public import IsaWitness.Std.UserView.Cycle.Internal.CycleEpilogue
public import IsaWitness.Std.UserView.Cycle.Internal.CycleProfilingLevel
public import IsaWitness.Std.Kit.Tools.ProjectionFrame
import all IsaWitness.Std.UserView.Cycle.Internal.CycleBttCuts
import all IsaWitness.Std.Arch.Translate.Internal.Run

import all IsaWitness.Std.UserView.UserView.ReleaseSetupFrame
import all IsaWitness.Std.UserView.UserView.ReleaseSetupFrameDefs
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Cycle.Internal.CycleLatchedNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleEpilogue
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

/-- Propagate the decoder NZCV frame to the end of the cycle for any selected
word. The two alternatives discard the diagnostic detail of the fault trace. -/
theorem gb10_sve_stage_one_end_flags {real : Type} [SailReal real]
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {w : BitVec 32} {detail : State → State → Prop}
    (H : SveFetchHyp s c acc)
    (q : Query) (eq : q.word = w) (matched : MatchesChipFull gb10 s.regs)
    (trace : ∃ drawn sF sX z, ReachExec s sF sX drawn w ∧
      (z.regs.PSTATE.N = s.regs.PSTATE.N ∧ z.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
      z.regs.PSTATE.C = s.regs.PSTATE.C ∧ z.regs.PSTATE.V = s.regs.PSTATE.V) ∧ (
      ((__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
        .error (.User (.Error_Undefined ())) z ∧
        execHandler drawn.1 drawn.2 (.Error_Undefined ()) z =
          .error (.User (.Error_ExceptionTaken ())) final) ∨
      ((__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
        .error (.User (.Error_ExceptionTaken ())) z ∧ userEnd z = .ok () final ∧ detail sX z))) :
    final.regs.PSTATE.N = s.regs.PSTATE.N ∧ final.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    final.regs.PSTATE.C = s.regs.PSTATE.C ∧ final.regs.PSTATE.V = s.regs.PSTATE.V := by
  obtain ⟨drawn,sF,sX,z,reach,flags,paths⟩ := trace
  rcases paths with ⟨bad,entry⟩ | ⟨dec,done,_⟩
  · have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
    obtain ⟨before,rec,same,_,_,_,_,receipt,_⟩ :=
      gb10_sve_undefined_trace H reach mem q eq matched bad entry
    obtain ⟨_,_,_,_,_,ps,_⟩ := receipt
    rw [ps,same]
    exact flags
  have endReady := sve_taken_ready H reach q eq matched dec
  have idle := ((cycleEpilogueReady_iff z).1 endReady).1
  obtain ⟨a,y,core,frame⟩ := userEndCore_run z
  cases a
  have read : (readReg Register.ShouldAdvanceSS : SailM Bool) y = .ok y.regs.ShouldAdvanceSS y := rfl
  rw [userEnd_eq_core] at done
  simp only [bind,EStateM.bind,Debug.Off.spePost_idle_run z idle,core,read] at done
  have last : observedFlags final = observedFlags y := by
    split at done
    · have h := advanceSoftwareStepFlags y
      rw [done] at h
      exact h
    · cases done
      rfl
  have first : observedFlags z = observedFlags s := by
    simpa only [observedFlags,Prod.mk.injEq] using flags
  simpa only [observedFlags,Prod.mk.injEq] using last.trans (frame.trans first)

end IsaWitness.Chip.GB10
end
