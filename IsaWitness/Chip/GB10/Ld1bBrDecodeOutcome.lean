/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMemoryDecode
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public import IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import IsaWitness.Std.Forms.Sve.Ld1bBr.Binding
import IsaWitness.Std.Forms.Sve.Ld1bBr.Decode

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Ld1bBr IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 14000

/-- The normal continuation is required only for allocated register indices,
with the actual vector length and the registers at dispatch. -/
theorem gb10_ld1bBr_outcome {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : RegistryV2.Ready ld1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (normal : (x.rm == 31#5) = false → ∀ t : State, t.regs = Register.SEE.set ld1bBr.seeIndex s.regs →
      CycleExecReady t → DecoderOutcome (finish x (SimdLength.lengthAt s.regs).toNat).run t) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  gb10_sve_memory_decode ld1bBr (encode x) s ready phase latch matched
    (k := finish x) (invalid := x.rm == 31#5) (binding x) (decode_eq x) normal

theorem gb10_ld1bBr_unallocated_outcome {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : RegistryV2.Ready ld1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) (bad : x.rm = 31#5) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  apply gb10_ld1bBr_outcome x s ready phase latch matched
  intro h
  simp [bad] at h

end IsaWitness.Chip.GB10
end
