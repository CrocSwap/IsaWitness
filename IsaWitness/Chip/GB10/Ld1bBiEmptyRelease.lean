/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiAlignedSat
public import IsaWitness.Chip.GB10.Ld1bBiEmptyAligned
public import IsaWitness.Chip.GB10.SveMemoryRelease
import IsaWitness.Std.Forms.Sve.Ld1bBi.Binding
import IsaWitness.Std.Forms.Sve.Ld1bBi.Decode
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

/-- The full decoder cannot report a model error or reset Branchtypetaken
when the selected predicate is empty and the base is safe. -/
theorem gb10_ld1bBi_empty_release {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : RegistryV2.Ready ld1bBi s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (safe : x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false)
    (mask : pValue (pg x) (Ld1bRegistry.predicateSize (lengthAt s.regs).toNat) s.regs = 0) :
    CntdTerminal (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine gb10_sve_memory_release ld1bBi (encode x) s ready phase latch matched
    (k := finish x) (invalid := false) (binding x) (decode_eq x) ?_
  intro _ t hr hp
  have pm : pValue (pg x) (Ld1bRegistry.predicateSize (lengthAt s.regs).toNat) t.regs = 0 := by rw [hr]; exact mask
  have good : x.rn.toNat ≠ 31 ∨ LdstKit.spBad t.regs = false := by rw [hr]; exact safe
  obtain ⟨z,ok,_,_,hz⟩ := Ld1bRegistry.empty_finish_safe x (lengthAt s.regs).toNat t hp good pm
  exact ⟨z,ok,hz⟩

theorem gb10_ld1bBi_empty_release_sat :
    ∃ (x : Fields) (s : State), RegistryV2.Ready ld1bBi s ∧ CycleExecReady s ∧
      ThisInstrA64 s.regs ∧ MatchesChipFull gb10 s.regs ∧
      x.rn.toNat = 31 ∧ LdstKit.spBad s.regs = false ∧
      pValue (pg x) (Ld1bRegistry.predicateSize (lengthAt s.regs).toNat) s.regs = 0 ∧
      ∀ (real : Type) [SailReal real], CntdTerminal (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  obtain ⟨x,s,r,p,e,m,vl,rn,_,safe,mask,_,_⟩ := ld1bBi_aligned_sat
  have pm : pValue (pg x) (Ld1bRegistry.predicateSize (lengthAt s.regs).toNat) s.regs = 0 := by
    rw [vl]
    exact mask
  exact ⟨x,s,r,p,e,m,rn,safe,pm,fun real _ => gb10_ld1bBi_empty_release x s r p e m (.inr safe) pm⟩

end IsaWitness.Chip.GB10
end
