/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBrEmptyRelease
public import IsaWitness.Chip.GB10.SveSelectedWord
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Ld1bBr IsaWitness.Std.Forms.Sve.Bytes
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 14000

theorem gb10_ld1bBr_selected_release {real : Type} [SailReal real]
    (q : Query) (x : Fields) (eq : encode x = q.word) (s : State)
    (sel : (decoder Empty).select q = some ld1bBrKey) (ready : Ready ld1bBr s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (valid : x.rm = 31#5 ∨ ((x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false) ∧
      pValue (pg x) (Sail.Int.toNatChecked (Int.ediv (SimdLength.lengthAt s.regs).toNat 8)) s.regs = 0)) :
    (⟨ld1bBrKey,ld1bBr⟩ : Pattern model).active q.word q.floor ∧
    (∃ e, lookup inventory ld1bBrKey = some e ∧ WordResult e q.word s) ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) s ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 q.word) s := by
  obtain ⟨active,result⟩ := sve_selected_word q ld1bBr (by simp [patterns]) sel ready
  refine ⟨active,result,?_⟩
  rw [← eq]
  refine ⟨?_,gb10_ld1bBr_empty_release x s ready phase latch matched valid⟩
  rcases valid with bad | ⟨base,zero⟩
  · exact gb10_ld1bBr_unallocated_outcome x s ready phase latch matched bad
  · exact gb10_ld1bBr_empty_aligned x s ready phase latch matched base zero

end IsaWitness.Chip.GB10
end
