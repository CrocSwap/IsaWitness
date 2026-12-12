/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.Cycle.Proof.S3ExcCalls
import all IsaWitness.Std.Cycle.Defs
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import all IsaWitness.Chip.GB10.SveMemoryTerminal
import IsaWitness.Chip.GB10.ReleaseMemoryFaultOutcome
public import IsaWitness.Chip.GB10.SveMemoryRelease
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarMemoryExecuteBtt
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
import all IsaWitness.Std.Kit.ReadyBtiStep
public import IsaWitness.Chip.GB10.SveLengthTerminal
public import IsaWitness.Chip.GB10.SveMemoryDecode
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarRegisterOffsetBtt
import all IsaWitness.Chip.GB10.BtiLiveness
public import IsaWitness.Chip.GB10.SveCntdTerminal
import all IsaWitness.Chip.GB10.SveCntdTerminal
public import IsaWitness.Chip.GB10.SveCntdAccess
public import IsaWitness.Chip.GB10.SveCntdTrap
import all IsaWitness.Chip.GB10.FpEntryLiveness
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SimdShiftRetry
import all IsaWitness.Std.UserView.Decode.Forms.Internal.EodProgramNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.A64EL0
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SeeRetry
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Kit.GprResult

import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.BtiStep
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.SveAccess IsaWitness.Std.SveCount IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1700000

open Forms.Sve LdstKit

open BtiStep

/-- A taken exception with a user-mode final level cannot originate in the
branch-target guard. It must come from the valid continuation. -/
theorem sve_eod_level (p : Prog) (invalid bti : Bool) (s : State)
    (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) {ex : exception} {t : State}
    (ran : (gate bti (EodCases.eodW bti (if invalid then undefinedBody else p))).run s =
      .error (.User ex) t) (hTaken : IsExceptionTaken ex = true)
    (hUser : t.regs.PSTATE.EL = EL0) :
    invalid = false ∧ p.run s = .error (.User ex) t := by
  have sve : featureAt s.regs .FEAT_SVE = true :=
    featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)
  have on : enabled s.regs = true := by simp [enabled, sve]
  simp only [gate, testRegs, Prog.run_test, on, ite_true] at ran
  have body : (if invalid then undefinedBody else p).run s = .error (.User ex) t := by
    cases bti
    · exact ran
    cases fault : btiFault s
    · simpa only [EodCases.eodW, ite_true, Prog.run_test, fault, Bool.false_eq_true, ite_false] using ran
    · have cfg : CycleSynchronousEntryConfig s.regs :=
        ⟨entryLivenessConfig_of_matches matched,gb10_no_tme matched,
          featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)⟩
      obtain ⟨after,before,_,_,hFault,_,_,_,_,_,outcome⟩ :=
        Cycle.Proof.branchTargetException_call_taken (pcBits s) s phase cfg encoding.not_t16
      obtain ⟨el,_,_,_,levels,_,target,_⟩ := (Cycle.exceptionOutcome_iff _ _ _).1 outcome
      simp only [EodCases.eodW, ite_true, Prog.run_test, fault, EodCases.bteCall, Prog.run_call,
        Call.run, Exc.run, hFault] at ran
      cases ran
      rw [target] at hUser
      rcases levels with rfl | rfl <;> exact absurd hUser (by decide)
  cases hi : invalid
  · exact ⟨rfl, by simpa only [hi, Bool.false_eq_true, ite_false] using body⟩
  · rw [hi] at body
    change EStateM.Result.error (Sail.Error.User (exception.Error_Undefined ())) s =
      (.error (.User ex) t : EStateM.Result (Sail.Error exception) State Unit) at body
    cases body
    contradiction

end IsaWitness.Chip.GB10
end
