/- SPDX-License-Identifier: Apache-2.0 -/
module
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

/-- A branch target fault takes the exception. An invalid encoding raises
undefined without changing state. All remaining handler calls come from p. -/
theorem sve_eod_profile (p : Prog) (invalid bti : Bool) (s : State)
    (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) {ex : exception} {t : State}
    (ran : (gate bti (EodCases.eodW bti (if invalid then undefinedBody else p))).run s =
      .error (.User ex) t) (kind : (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true) :
    t.regs = s.regs ∨ (invalid = false ∧ p.run s = .error (.User ex) t) := by
  have sve : featureAt s.regs .FEAT_SVE = true :=
    featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)
  have on : enabled s.regs = true := by simp [enabled, sve]
  simp only [gate, testRegs, Prog.run_test, on, ite_true] at ran
  have body : (if invalid then undefinedBody else p).run s = .error (.User ex) t := by
    cases bti
    · exact ran
    cases fault : btiFault s
    · simpa only [EodCases.eodW, ite_true, Prog.run_test, fault, Bool.false_eq_true, ite_false] using ran
    · have step := ((cycleExecReady_iff s).1 phase).1
      have quiet : CatchQuiet s := catchQuiet_of_off s s step.off ⟨rfl,rfl,rfl,rfl⟩
      obtain ⟨after,taken⟩ := gb10_branchTargetException_taken (pcBits s) s step.user
        (haltedAt_of_off step.off) quiet encoding matched
      simp only [EodCases.eodW, ite_true, Prog.run_test, fault, EodCases.bteCall, Prog.run_call,
        Call.run, Exc.run, taken] at ran
      cases ran
      contradiction
  cases hi : invalid
  · exact .inr ⟨rfl, by simpa only [hi, Bool.false_eq_true, ite_false] using body⟩
  · rw [hi] at body
    change EStateM.Result.error (Sail.Error.User (exception.Error_Undefined ())) s =
      (.error (.User ex) t : EStateM.Result (Sail.Error exception) State Unit) at body
    cases body
    exact .inl rfl

end IsaWitness.Chip.GB10
end
