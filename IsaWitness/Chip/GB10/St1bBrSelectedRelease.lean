/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBrEmptyRelease
public import IsaWitness.Chip.GB10.SveSelectedWord

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Forms.Sve.St1bBr Forms.Sve.Bytes RegistryV2.Sve SimdLength
set_option autoImplicit false

open RegistryV2

theorem gb10_st1bBr_selected_release {real : Type} [SailReal real] (q : Query) (x : Fields) (s : State)
    (eq : encode x = q.word) (sel : (decoder Empty).select q = some st1bBrKey)
    (ready : Ready st1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (baseReg : x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false)
    (hp : pValue (pg x) (Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8)) s.regs = 0) :
    (⟨st1bBrKey,st1bBr⟩ : Pattern model).active q.word q.floor ∧
    (∃ e, lookup inventory st1bBrKey = some e ∧ WordResult e q.word s) ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) s ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 q.word) s := by
  obtain ⟨active, result⟩ := sve_selected_word q st1bBr
    (by simp only [patterns, List.mem_cons, true_or, or_true]) sel ready
  refine ⟨active, result, ?_⟩
  rw [← eq]
  exact ⟨gb10_st1bBr_empty_length x s ready phase latch matched baseReg hp,
    gb10_st1bBr_empty_release x s ready phase latch matched baseReg hp⟩

end IsaWitness.Chip.GB10
end
