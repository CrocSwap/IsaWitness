/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveBodyDecodeOutcome
public import IsaWitness.Chip.GB10.PtrueExecuteOutcome
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import IsaWitness.Std.Forms.Sve.Ptrue.Binding
import IsaWitness.Std.Forms.Sve.Ptrue.Decode

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Ptrue IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false

theorem gb10_ptrue_outcome {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : RegistryV2.Ready ptrue s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  gb10_sve_decode_outcome ptrue (encode x) s ready phase latch matched
    (body := fun bti => body bti x) (binding x) (decode_eq x) (gb10_ptrue_execute_outcome x)

end IsaWitness.Chip.GB10
end
