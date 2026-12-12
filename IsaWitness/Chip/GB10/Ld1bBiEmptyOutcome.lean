/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiEmptyFinish
public import IsaWitness.Chip.GB10.Ld1bBiDecodeOutcome
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Ld1bBi IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.SimdLength
open IsaWitness.Std.Forms.Sve.Bytes
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

/-- Inactive LD1B requires no mapping or memory callback at 128 bits. -/
theorem gb10_ld1bBi_empty_outcome {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : RegistryV2.Ready ld1bBi s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (vl : (lengthAt s.regs).toNat = 128) (baseReg : x.rn.toNat ≠ 31)
    (mask : pValue (pg x) 16 s.regs = 0#16) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  apply gb10_ld1bBi_outcome x s ready phase latch matched
  intro t hr hp
  have pm : pValue (pg x) 16 t.regs = 0#16 := by rw [hr]; exact mask
  obtain ⟨z,ok,_,_,hz⟩ := Ld1bRegistry.empty_finish x t hp baseReg pm
  rw [vl]
  exact cycleDecodeOutcome_of_ok ok hz

end IsaWitness.Chip.GB10
end
