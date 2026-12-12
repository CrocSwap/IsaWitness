/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiInactiveRelease
public import IsaWitness.Chip.GB10.Ld1bBiExactTransfer
public import IsaWitness.Chip.GB10.Ld1bBiGuardRelease
public import IsaWitness.Chip.GB10.Ld1bInactiveMask
public import IsaWitness.Chip.GB10.Ld1bBiIdleRelease
public import IsaWitness.Chip.GB10.SveSelectedWord
import IsaWitness.Std.Forms.Sve.Ld1bBi.Encode
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Ld1bBi IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
open IsaWitness.Std.SimdLength IsaWitness.Std.Forms.Sve.Bytes
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

theorem gb10_ld1bBi_exact_query_release {real : Type} [SailReal real] (q : Query) (x : Fields) (s : State)
    (sel : (decoder Empty).select q = some ld1bBiKey) (eq : encode x = q.word)
    (ready : Ready ld1bBi s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (post : Forms.Sve.Mask.anyActive
        (pValue (pg x) (Ld1bRegistry.predicateSize (lengthAt s.regs).toNat) s.regs) 8 = true →
      (x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false) → Ld1bRegistry.ExactTransferPost x s) :
    (⟨ld1bBiKey,ld1bBi⟩ : Pattern model).active q.word q.floor ∧
    (∃ e, lookup inventory ld1bBiKey = some e ∧ WordResult e q.word s) ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) s ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 q.word) s := by
  have fallback := gb10_ld1bBi_inactive_release (real := real) q x s sel eq ready phase latch matched
  cases active : Forms.Sve.Mask.anyActive
      (pValue (pg x) (Ld1bRegistry.predicateSize (lengthAt s.regs).toNat) s.regs) 8 with
  | false => exact fallback (.inl active)
  | true =>
    by_cases safe : x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false
    · obtain ⟨hit,res⟩ := sve_selected_word q ld1bBi (by simp [patterns]) sel ready
      refine ⟨hit,res,?_⟩
      rw [← eq]
      exact gb10_ld1bBi_exact_transfer_release x s ready phase latch matched active safe (post active safe)
    · simp only [not_or, Classical.not_not, Bool.not_eq_false] at safe
      exact fallback (.inr safe)

end IsaWitness.Chip.GB10
end
