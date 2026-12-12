/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveCntdOutcome
public import IsaWitness.Std.Forms.Sve.Dup.Body
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.VectorCycleReady
import all IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Base.Draw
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
open IsaWitness.Std.SveAccess IsaWitness.Std.Forms.Sve.Dup IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1700000

private theorem write_returns {n : Nat} (d : Fin 32) (v : BitVec n) (s : State) :
    ∃ t u, (Forms.Sve.Write.writeZ d v).run s = .ok () t ∧
      t.regs = SimdReg.updateZ d u s.regs := by
  have store (q : State) (hr : q.regs = s.regs) :
      ∃ t u, (SimdReg.store d (fun _ => v) n).run q = .ok () t ∧
        t.regs = SimdReg.updateZ d u s.regs := by
    obtain ⟨z, took⟩ := undef_pure .bool trivial (nextLabel 514 q) (bumpState 514 q)
    simp only [SimdReg.store, SimdReg.storeWith, Prog.run_choose, took]
    rw [← hr]
    exact ⟨_, _, rfl, rfl⟩
  simp only [Forms.Sve.Write.writeZ, testRegs, Prog.run_test]
  split <;> rw [lengthSetup_run] <;> exact store _ (BtiStep.bumpsState_regs _ _)

theorem dup_finish_returns (d : Fin 32) (vl w : Nat) (rn : BitVec 5) (s : State) :
    ∃ t u, (finish d vl w rn).run s = .ok () t ∧ t.regs = SimdReg.updateZ d u s.regs := by
  obtain ⟨init, took⟩ := undef_pure (.bits vl) trivial (nextLabel 5407 (bumpState 5406 s))
    (bumpState 5407 (bumpState 5406 s))
  simp only [finish, Prog.run_bump, Prog.run_peek, Prog.run_choose, took]
  exact write_returns _ _ _

theorem dup_finish_terminal (d : Fin 32) (vl w : Nat) (rn : BitVec 5) (s : State) :
    CntdTerminal (finish d vl w rn).run s := by
  obtain ⟨t, u, ran, regs⟩ := dup_finish_returns d vl w rn s
  refine ⟨⟨noME_of_ok ran, ?_⟩, ?_⟩
  · rw [ran]
    trivial
  · intro valid
    rw [ran]
    change BttNotReset t.regs
    rw [regs]
    exact valid

theorem dup_finish_outcome (d : Fin 32) (vl w : Nat) (rn : BitVec 5) (s : State)
    (phase : CycleExecReady s) : DecoderOutcome (finish d vl w rn).run s := by
  obtain ⟨t, u, ran, regs⟩ := dup_finish_returns d vl w rn s
  exact cycleDecodeOutcome_of_ok ran (Decode.cycleExecReady_sameRegs regs
    (cycleExecReady_updateZ s phase d u))

end IsaWitness.Chip.GB10
end
