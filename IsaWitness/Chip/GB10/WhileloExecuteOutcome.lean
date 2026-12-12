/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLengthOutcome
public import IsaWitness.Chip.GB10.WhileloFinishOutcome
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open SveAccess SveCount SimdAccess SimdLength Regime
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

open Forms.Sve.Whilelo

theorem gb10_whilelo_execute_outcome (x : Fields) (bti : Bool) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (body bti x).run s :=
  gb10_sve_length_outcome (fun vl => finish (destination x) vl (width x) (rsize x) x.rn x.rm)
    bti s cfg phase encoding matched (whilelo_finish_outcome x)

end IsaWitness.Chip.GB10
end
