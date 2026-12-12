/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveProgOutcome
public import IsaWitness.Std.Forms.Sve.Length.Defs
public import IsaWitness.Std.Forms.Sve.Length.Gate
import all IsaWitness.Chip.GB10.ReleaseSystemOutcome
public import IsaWitness.Chip.GB10.SveCntdRelease
public import IsaWitness.Std.Arch.Kit.SveAccess.Entry
public import IsaWitness.Chip.GB10.VectorDecodeOutcome
import all IsaWitness.Chip.GB10.MsrSystemTrapPhase
import all IsaWitness.Chip.GB10.ReleaseFpEntryOutcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Kit.GprResult
import all IsaWitness.Std.Model.Regime

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open SveAccess SveCount SimdAccess SimdLength Regime
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

open Forms.Sve

theorem gb10_sve_length_outcome (k : Nat → Prog) (bti : Bool) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (normal : ∀ vl t, CycleExecReady t → DecoderOutcome (k vl).run t) :
    DecoderOutcome (withVL fun vl => gate bti (EodCases.eodW bti (checkSVE (k vl)))).run s := by
  have afterVL (vl : Nat) (t : State) (same : t.regs = s.regs) :
      DecoderOutcome (gate bti (EodCases.eodW bti (checkSVE (k vl)))).run t := by
    have m : MatchesChipFull gb10 t.regs := same.symm ▸ matched
    have sve : featureAt t.regs .FEAT_SVE = true :=
      featureAt_of_commonFeature (matchesChip_of_full m) (by decide)
    have on : enabled t.regs = true := by simp [enabled, sve]
    have ph := Decode.cycleExecReady_sameRegs (t := t) same phase
    have enc : ThisInstrA64 t.regs := same.symm ▸ encoding
    refine decoderOutcome_of_eq (q := (EodCases.eodW bti (checkSVE (k vl))).run) (t := t) ?_ ?_
    · simp only [gate, testRegs, Prog.run_test, on, ite_true]
    exact gb10_eodProgram_outcome _ _ t ph enc m fun _ =>
      gb10_sve_prog_outcome _ t (same.symm ▸ cfg) ph enc m (normal vl)
  let t := BtiStep.bumpsState (lengthSites (streaming s.regs) s.regs) s
  have h := afterVL (lengthAt s.regs).toNat t (BtiStep.bumpsState_regs _ _)
  apply decoderOutcome_of_eq _ h
  cases hs : streaming s.regs <;>
    simp only [t, withVL, testRegs, Prog.run_test, hs, Bool.false_eq_true, ite_false, ite_true,
      lengthSetup_run, Prog.run_peek, BtiStep.bumpsState_regs]

end IsaWitness.Chip.GB10
end
