/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBrEmptyLength

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Ld1bBr IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 14000

theorem ld1bBr_empty_finish (x : Fields) (s : State) (phase : CycleExecReady s)
    (base : x.rn.toNat ≠ 31) (zero : pValue (pg x) 16 s.regs = 0#16) :
    ∃ t : State, (finish x 128).run s = .ok () t ∧ t.mem = s.mem ∧
      t.events = s.events ∧ CycleExecReady t :=
  ld1bBr_empty_finish_vl 128 x s phase base zero

theorem gb10_ld1bBr_empty_outcome {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : RegistryV2.Ready ld1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (vl : (SimdLength.lengthAt s.regs).toNat = 128)
    (base : x.rn.toNat ≠ 31) (zero : pValue (pg x) 16 s.regs = 0#16) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  gb10_ld1bBr_empty_length x s ready phase latch matched base (by rw [vl]; exact zero)

end IsaWitness.Chip.GB10
end
