/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBrEmptyAligned

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Ld1bBr IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 14000

theorem ld1bBr_empty_finish_vl (vl : Nat) (x : Fields) (s : State) (phase : CycleExecReady s)
    (base : x.rn.toNat ≠ 31) (zero : pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs = 0) :
    ∃ t : State, (finish x vl).run s = .ok () t ∧ t.mem = s.mem ∧
      t.events = s.events ∧ CycleExecReady t :=
  ld1bBr_empty_finish_base vl x s phase (.inl base) zero

theorem gb10_ld1bBr_empty_length {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : RegistryV2.Ready ld1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (base : x.rn.toNat ≠ 31) (zero : pValue (pg x) (Sail.Int.toNatChecked (Int.ediv (SimdLength.lengthAt s.regs).toNat 8)) s.regs = 0) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  gb10_ld1bBr_empty_aligned x s ready phase latch matched (.inl base) zero

end IsaWitness.Chip.GB10
end
