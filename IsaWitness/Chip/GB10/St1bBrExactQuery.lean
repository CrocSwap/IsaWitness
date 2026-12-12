/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBrExactTransfer
public import IsaWitness.Chip.GB10.St1bBrInactiveRelease
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Forms.Sve Forms.Sve.St1bBr Forms.Sve.Bytes RegistryV2.Sve SimdLength
set_option autoImplicit false

open RegistryV2

theorem gb10_st1bBr_exact_query {real : Type} [SailReal real] (q : Query) (x : Fields) (s : State)
    (eq : encode x = q.word) (sel : (decoder Empty).select q = some st1bBrKey)
    (ready : Ready st1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (go : x.rm ≠ 31#5 → Forms.Sve.Mask.anyActive (pValue (pg x)
      (Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8)) s.regs) (width x) = true →
      (x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false) →
      ∀ (t u : State) (seed : AccessDescriptor),
      t.regs = Register.SEE.set st1bBr.seeIndex s.regs →
      t.mem = s.mem → t.events = s.events → t.tags = s.tags → CycleExecReady t →
      u.regs = t.regs → u.mem = t.mem → u.events = t.events → CycleExecReady u →
      let vl := (SimdLength.lengthAt s.regs).toNat
      let mask := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) t.regs
      let walk := Bytes.store mask (zValue (zt x) vl t.regs) (width x) (lanes x vl)
        (address (Bytes.base x.rn t.regs, offset x.rm t.regs))
        (Mem.accSVEV2 .MemOp_STORE false true true seed t.regs)
      DecoderOutcome walk.run u ∧ CntdTerminal walk.run u) :
    (⟨st1bBrKey,st1bBr⟩ : Pattern model).active q.word q.floor ∧
    (∃ e, lookup inventory st1bBrKey = some e ∧ WordResult e q.word s) ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) s ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 q.word) s := by
  let mask := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8)) s.regs
  have early := gb10_st1bBr_inactive_release (real := real) q x s eq sel ready phase latch matched
  by_cases bad : x.rm = 31#5
  · exact early (.inl bad)
  cases h : Forms.Sve.Mask.anyActive mask (width x) with
  | false => exact early (.inr (.inl h))
  | true =>
    by_cases safe : x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false
    · obtain ⟨active,result⟩ := sve_selected_word q st1bBr (by simp [patterns]) sel ready
      refine ⟨active,result,?_⟩
      rw [← eq]
      exact gb10_st1bBr_exact_transfer x s ready phase latch matched safe h (go bad h safe)
    · have sp : x.rn.toNat = 31 := Classical.byContradiction fun ne => safe (.inl ne)
      have fail : LdstKit.spBad s.regs = true := by
        cases e : LdstKit.spBad s.regs
        · exact False.elim (safe (.inr e))
        · rfl
      exact early (.inr (.inr ⟨sp,fail⟩))

end IsaWitness.Chip.GB10
end
