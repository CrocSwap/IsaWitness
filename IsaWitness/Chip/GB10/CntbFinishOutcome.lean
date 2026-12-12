/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveCntdOutcome
public import IsaWitness.Std.Forms.Sve.Cntb.Finish
public import IsaWitness.Std.Forms.Sve.Cntb.Defs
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
open IsaWitness.Std.SveAccess IsaWitness.Std.Forms.Sve.Cntb IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1700000

/-- CNTB updates at most its destination GPR. Both branch tracking fields
and PSTATE are unchanged, including for the discard register. -/
theorem cntb_finish_returns (x : Fields) (s : State) :
    ∃ t, (finish x.imm4 x.pattern x.rd).run s = .ok () t ∧
      t.regs = Forms.AddSubShift.writeX64 x.rd (countValue x.imm4 x.pattern s.regs) s.regs ∧
      t.regs.Branchtypetaken = s.regs.Branchtypetaken ∧
      t.regs.BTypeNext = s.regs.BTypeNext ∧ t.regs.PSTATE = s.regs.PSTATE := by
  obtain ⟨t, ran, regs⟩ := finish_returns x.imm4 x.pattern x.rd s
  refine ⟨t,ran,regs,?_⟩
  rw [regs]
  unfold Forms.AddSubShift.writeX64
  split <;> exact ⟨rfl,rfl,rfl⟩

theorem cntb_finish_terminal (x : Fields) (s : State) :
    CntdTerminal (finish x.imm4 x.pattern x.rd).run s := by
  obtain ⟨t, ran, regs⟩ := finish_returns x.imm4 x.pattern x.rd s
  refine ⟨⟨noME_of_ok ran, ?_⟩, ?_⟩
  · rw [ran]
    trivial
  · intro valid
    rw [ran]
    change BttNotReset t.regs
    rw [regs]
    unfold BttNotReset Forms.AddSubShift.writeX64
    split <;> exact valid

theorem cntb_finish_outcome (x : Fields) (s : State) (phase : CycleExecReady s) :
    DecoderOutcome (finish x.imm4 x.pattern x.rd).run s := by
  obtain ⟨t, ran, regs⟩ := finish_returns x.imm4 x.pattern x.rd s
  exact cycleDecodeOutcome_of_ok ran (Decode.cycleExecReady_sameRegs regs (cycleExecReady_writeX64 s phase x.rd _))

end IsaWitness.Chip.GB10
end
