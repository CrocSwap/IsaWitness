/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveCntdOutcome
public import IsaWitness.Chip.GB10.PtrueFinishReturns
public import IsaWitness.Std.Forms.Sve.Ptrue.Body
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.Model.UserView.LocAlg
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.Kit.AddSubShift.Core.Defs
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SimdShiftRetry
import all IsaWitness.Std.UserView.Decode.Forms.Internal.EodProgramNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.A64EL0
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SeeRetry
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Kit.GprResult

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.SveAccess IsaWitness.Std.Forms.Sve.Ptrue IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1700000

open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Forms.Sve

theorem ptrue_finish_terminal (x : Fields) (vl : Nat) (s : State) :
    CntdTerminal (finish (destination x) vl (width x) x.pattern).run s := by
  obtain ⟨t, _, ran, _, btt, _⟩ := ptrue_finish_returns (destination x) vl (width x) x.pattern s
  refine ⟨⟨noME_of_ok ran, ?_⟩, ?_⟩
  · rw [ran]
    trivial
  · intro valid
    rw [ran]
    change BttNotReset t.regs
    unfold BttNotReset
    rw [btt]
    exact valid

theorem updateP_ready (pd : Fin 16) (v : BitVec 256) (s : State) (phase : CycleExecReady s) :
    CycleExecReady {s with regs := Write.updateP pd v s.regs} := by
  apply cycleExecReady_frames_disjoint _ _ (Write.updateP_frames pd v) s _ phase
  revert pd
  decide +kernel

theorem ptrue_finish_outcome (x : Fields) (vl : Nat) (s : State) (phase : CycleExecReady s) :
    DecoderOutcome (finish (destination x) vl (width x) x.pattern).run s := by
  obtain ⟨t, v, ran, regs, _⟩ := ptrue_finish_returns (destination x) vl (width x) x.pattern s
  exact cycleDecodeOutcome_of_ok ran (Decode.cycleExecReady_sameRegs regs
    (updateP_ready (destination x) v s phase))

end IsaWitness.Chip.GB10
end
