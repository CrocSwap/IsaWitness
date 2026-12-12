/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiEmptyOutcome
public import IsaWitness.Chip.GB10.St1bBiDecodeOutcome
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.St1bBi IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.SimdLength
open IsaWitness.Std.Forms.Sve.Bytes
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

/-- Inactive ST1B with aligned SP requires no mapping or memory callback at the current vector length. -/
theorem gb10_st1bBi_empty_aligned {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : RegistryV2.Ready st1bBi s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (aligned : LdstKit.spBad s.regs = false)
    (mask : pValue (pg x) (St1bBiRegistry.predicateSize (lengthAt s.regs).toNat) s.regs = 0) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  apply gb10_st1bBi_outcome x s ready phase latch matched
  intro t hr hp
  have pm : pValue (pg x) (St1bBiRegistry.predicateSize (lengthAt s.regs).toNat) t.regs = 0 := by rw [hr]; exact mask
  have good : LdstKit.spBad t.regs = false := by rw [hr]; exact aligned
  obtain ⟨z,ok,_,_,hz⟩ := St1bBiRegistry.empty_finish_safe x (lengthAt s.regs).toNat t hp (.inr good) pm
  exact cycleDecodeOutcome_of_ok ok hz

end IsaWitness.Chip.GB10
end
