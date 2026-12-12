/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveProgOutcome
public import IsaWitness.Chip.GB10.CntbFinishOutcome
public import IsaWitness.Std.Forms.Sve.Cntb.Execute
import all IsaWitness.Std.Forms.Sve.Cntb.Defs
import all IsaWitness.Std.Model.SimdAccess

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Cntb IsaWitness.Std.SveAccess
set_option autoImplicit false

theorem gb10_cntb_execute_outcome (x : Fields) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (checkSVE (finish x.imm4 x.pattern x.rd)).run s :=
  gb10_sve_prog_outcome _ s cfg phase encoding matched (cntb_finish_outcome x)

theorem gb10_cntb_exec_outcome (x : Fields) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (execBody x) s := by
  have sve : featureAt s.regs .FEAT_SVE = true :=
    featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)
  have on : available s.regs = true := by simp [available,sve]
  exact decoderOutcome_of_eq (exec_eq x s cfg on)
    (gb10_cntb_execute_outcome x s cfg phase encoding matched)

end IsaWitness.Chip.GB10
end
