/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.WhileloFinishReturns
public import IsaWitness.Chip.GB10.PtrueFinishOutcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.NzcvCycleReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.Forms.Sve.Whilelo.Body

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.Sve.Whilelo
open IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1200000

theorem whilelo_finish_terminal (x : Fields) (vl : Nat) (s : State) :
    CntdTerminal (finish (destination x) vl (width x) (rsize x) x.rn x.rm).run s := by
  obtain ⟨t,_,_,ran,_,btt,_⟩ :=
    whilelo_finish_returns (destination x) vl (width x) (rsize x) x.rn x.rm s
  refine ⟨⟨noME_of_ok ran, ?_⟩, ?_⟩
  · rw [ran]
    trivial
  · intro valid
    rw [ran]
    change BttNotReset t.regs
    unfold BttNotReset
    rw [btt]
    exact valid

theorem whilelo_finish_outcome (x : Fields) (vl : Nat) (s : State) (phase : CycleExecReady s) :
    DecoderOutcome (finish (destination x) vl (width x) (rsize x) x.rn x.rm).run s := by
  obtain ⟨t,f,v,ran,regs,_⟩ :=
    whilelo_finish_returns (destination x) vl (width x) (rsize x) x.rn x.rm s
  exact cycleDecodeOutcome_of_ok ran (Decode.cycleExecReady_sameRegs regs
    (updateP_ready (destination x) v _ (cycleExecReady_nzcv s f phase)))

end IsaWitness.Chip.GB10
end
