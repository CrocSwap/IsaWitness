/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBrIdleRelease
public import IsaWitness.Chip.GB10.Ld1bBrActiveFaultRelease
public import IsaWitness.Chip.GB10.Ld1bBrSelectedRelease
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Forms.Sve.Ld1bBr Forms.Sve.Bytes RegistryV2.Sve SimdLength
set_option autoImplicit false

open RegistryV2

theorem gb10_ld1bBr_guard_release {real : Type} [SailReal real] (q : Query) (x : Fields) (s : State)
    (eq : encode x = q.word) (sel : (decoder Empty).select q = some ld1bBrKey)
    (ready : Ready ld1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (guard : let mask := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8)) s.regs
             x.rm = 31#5 ∨ mask = 0 ∨
               (x.rn.toNat = 31 ∧ LdstKit.spBad s.regs = true ∧ Forms.Sve.Mask.anyActive mask 8 = true)) :
    (⟨ld1bBrKey,ld1bBr⟩ : Pattern model).active q.word q.floor ∧
    (∃ e, lookup inventory ld1bBrKey = some e ∧ WordResult e q.word s) ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) s ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 q.word) s := by
  rcases guard with bad | rest
  · exact gb10_ld1bBr_selected_release q x eq s sel ready phase latch matched (.inl bad)
  obtain ⟨active,result⟩ := sve_selected_word q ld1bBr (by simp [patterns]) sel ready
  refine ⟨active,result,?_⟩
  rw [← eq]
  rcases rest with empty | ⟨sp,fail,on⟩
  · exact gb10_ld1bBr_idle_release x s ready phase latch matched empty
  · exact gb10_ld1bBr_active_fault_release x s ready phase latch matched sp fail on

end IsaWitness.Chip.GB10
end
