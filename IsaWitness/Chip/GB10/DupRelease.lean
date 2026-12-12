/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveBodyRelease
public import IsaWitness.Chip.GB10.DupFinishOutcome
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import IsaWitness.Std.Forms.Sve.Dup.Binding
import IsaWitness.Std.Forms.Sve.Dup.Decode

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Dup IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false

theorem gb10_dup_release {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : RegistryV2.Ready dup s) (step : StepReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    CntdTerminal (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  gb10_sve_release dup (encode x) s ready step latch matched
    (k := fun vl => finish (destination x) vl (width x) x.rn) (binding x) (decode_eq x) (fun vl => dup_finish_terminal _ vl _ _)

end IsaWitness.Chip.GB10
end
