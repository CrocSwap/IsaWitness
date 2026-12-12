/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiIdleFinish
public import IsaWitness.Chip.GB10.Ld1bBiAlignedSat
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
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

/-- Inactive LD1B requires no mapping or memory callback at the current vector length. -/
theorem gb10_ld1bBi_idle_outcome {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : RegistryV2.Ready ld1bBi s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (mask : pValue (pg x) (Ld1bRegistry.predicateSize (lengthAt s.regs).toNat) s.regs = 0) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  apply gb10_ld1bBi_outcome x s ready phase latch matched
  intro t hr hp
  have pm : pValue (pg x) (Ld1bRegistry.predicateSize (lengthAt s.regs).toNat) t.regs = 0 := by rw [hr]; exact mask
  have mt : MatchesChipFull gb10 t.regs := by rw [hr]; exact matched
  exact Ld1bRegistry.idle_finish_outcome x _ t hp mt pm

theorem gb10_ld1bBi_idle_sat :
    ∃ (x : Fields) (s : State), RegistryV2.Ready ld1bBi s ∧ CycleExecReady s ∧
      ThisInstrA64 s.regs ∧ MatchesChipFull gb10 s.regs ∧ x.rn.toNat = 31 ∧
      pValue (pg x) (Ld1bRegistry.predicateSize (lengthAt s.regs).toNat) s.regs = 0 ∧
      ∀ (real : Type) [SailReal real], DecoderOutcome (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  obtain ⟨x,s,r,p,e,m,vl,rn,_,_,mask,_,_⟩ := ld1bBi_aligned_sat
  have pm : pValue (pg x) (Ld1bRegistry.predicateSize (lengthAt s.regs).toNat) s.regs = 0 := by
    rw [vl]
    exact mask
  exact ⟨x,s,r,p,e,m,rn,pm,fun real _ => gb10_ld1bBi_idle_outcome x s r p e m pm⟩

end IsaWitness.Chip.GB10
end
