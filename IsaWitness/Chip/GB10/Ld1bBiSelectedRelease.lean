/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiEmptyRelease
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

theorem gb10_ld1bBi_selected_release {real : Type} [SailReal real] (q : Query) (x : Fields) (s : State)
    (sel : (decoder Empty).select q = some ld1bBiKey) (eq : encode x = q.word)
    (ready : Ready ld1bBi s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (safe : x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false)
    (mask : pValue (pg x) (Ld1bRegistry.predicateSize (lengthAt s.regs).toNat) s.regs = 0) :
    (⟨ld1bBiKey,ld1bBi⟩ : Pattern model).active q.word q.floor ∧
    (∃ e, lookup inventory ld1bBiKey = some e ∧ WordResult e q.word s) ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) s ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 q.word) s := by
  obtain ⟨active,res⟩ := sve_selected_word q ld1bBi (by simp [patterns]) sel ready
  refine ⟨active,res,?_⟩
  rw [← eq]
  exact ⟨gb10_ld1bBi_empty_aligned x s ready phase latch matched safe mask,
    gb10_ld1bBi_empty_release x s ready phase latch matched safe mask⟩

theorem gb10_ld1bBi_selected_sat :
    ∃ (q : Query) (x : Fields) (s : State), (decoder Empty).select q = some ld1bBiKey ∧
      encode x = q.word ∧ Ready ld1bBi s ∧ CycleExecReady s ∧ ThisInstrA64 s.regs ∧
      MatchesChipFull gb10 s.regs ∧ x.rn.toNat = 31 ∧ LdstKit.spBad s.regs = false ∧
      pValue (pg x) (Ld1bRegistry.predicateSize (lengthAt s.regs).toNat) s.regs = 0 ∧
      (∃ e, lookup inventory ld1bBiKey = some e ∧ WordResult e q.word s) ∧
      ∀ (real : Type) [SailReal real], DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) s ∧
        CntdTerminal (__DecodeExecute (real := real) .__A64 q.word) s := by
  obtain ⟨x,s,r,p,e,m,rn,good,mask,_⟩ := gb10_ld1bBi_empty_release_sat
  let row : Pattern model := ⟨ld1bBiKey,ld1bBi⟩
  have mem : row ∈ patterns := by simp [row,patterns]
  have hit : row.active (encode x) (-1) := ⟨of_decide_eq_true rfl, encode_mask x⟩
  let q : Query := ⟨encode x,-1,row,mem,hit⟩
  have sel : (decoder Empty).select q = some ld1bBiKey := pattern_first masks_separated mem hit
  exact ⟨q,x,s,sel,rfl,r,p,e,m,rn,good,mask,(sve_selected_word q ld1bBi mem sel r).2,
    fun real _ => (gb10_ld1bBi_selected_release (real := real) q x s sel rfl r p e m (.inr good) mask).2.2⟩

end IsaWitness.Chip.GB10
end
