/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Length.Defs
public import IsaWitness.Std.Forms.Sve.Length.Gate
import all IsaWitness.Chip.GB10.ReleaseSystemOutcome
public import IsaWitness.Chip.GB10.SveProgAccess
public import IsaWitness.Chip.GB10.SveCntdOutcome
import all IsaWitness.Chip.GB10.SveCntdOutcome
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

private theorem access_outcome (x : Prog) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (normal : ∀ t : State, t.regs = s.regs → CycleExecReady t → DecoderOutcome x.run t) :
    DecoderOutcome (checkSVE x).run s := by
  cases sve_prog_access_path x s matched with
  | normal t same eq =>
    exact decoderOutcome_of_eq eq (normal t same (Decode.cycleExecReady_sameRegs same phase))
  | undef t same eq =>
    exact cycleDecodeOutcome_of_undefined eq (Decode.cycleExecReady_sameRegs same phase)
  | vector t same el possible eq =>
    exact decoderOutcome_of_eq eq (cntd_sveTrap_outcome el t (same.symm ▸ cfg)
      (Decode.cycleExecReady_sameRegs same phase) (same.symm ▸ encoding) (same.symm ▸ matched) possible)
  | fp t same el possible eq =>
    exact decoderOutcome_of_eq eq (cntd_fpTrap_outcome el t (same.symm ▸ cfg)
      (Decode.cycleExecReady_sameRegs same phase) (same.symm ▸ encoding) (same.symm ▸ matched) possible)

open Forms.Sve

theorem gb10_sve_memory_outcome (k : Nat → Prog) (invalid bti : Bool) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (normal : invalid = false → ∀ t : State, t.regs = s.regs → CycleExecReady t →
      DecoderOutcome (k (lengthAt s.regs).toNat).run t) :
    DecoderOutcome (withVL fun vl => gate bti (EodCases.eodW bti
      (if invalid then undefinedBody else checkSVE (k vl)))).run s := by
  let t := BtiStep.bumpsState (lengthSites (streaming s.regs) s.regs) s
  let vl := (lengthAt s.regs).toNat
  let p := if invalid then undefinedBody else checkSVE (k vl)
  have same : t.regs = s.regs := BtiStep.bumpsState_regs _ _
  have m : MatchesChipFull gb10 t.regs := same.symm ▸ matched
  have sve : featureAt s.regs .FEAT_SVE = true :=
    featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)
  have on : enabled s.regs = true := by simp [enabled, sve]
  have ph := Decode.cycleExecReady_sameRegs (t := t) same phase
  have enc : ThisInstrA64 t.regs := same.symm ▸ encoding
  refine decoderOutcome_of_eq (q := (EodCases.eodW bti p).run) (t := t) ?_
    (gb10_eodProgram_outcome bti p t ph enc m ?_)
  · cases hs : streaming s.regs <;>
      simp only [t, p, vl, withVL, gate, testRegs, Prog.run_test, hs, Bool.false_eq_true,
        ite_false, ite_true, lengthSetup_run, Prog.run_peek, BtiStep.bumpsState_regs, on]
  intro _
  dsimp only [p]
  cases hi : invalid
  · exact access_outcome _ t (same.symm ▸ cfg) ph enc m fun u hu => normal hi u (hu.trans same)
  · exact cycleDecodeOutcome_of_undefined (t := t) rfl ph

end IsaWitness.Chip.GB10
end
