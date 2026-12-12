/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBrTransferRelease
public import IsaWitness.Chip.GB10.Ld1bBrInactiveRelease
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Forms.Sve.Ld1bBr Forms.Sve.Bytes RegistryV2.Sve SimdLength
set_option autoImplicit false

open RegistryV2

theorem gb10_ld1bBr_query_release {real : Type} [SailReal real] (q : Query) (x : Fields) (s : State)
    (eq : encode x = q.word) (sel : (decoder Empty).select q = some ld1bBrKey)
    (ready : Ready ld1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (go : let vl := (lengthAt s.regs).toNat
          let p := Sail.Int.toNatChecked (Int.ediv vl 8)
          x.rm ≠ 31#5 → Forms.Sve.Mask.anyActive (pValue (pg x) p s.regs) 8 = true →
          (x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false) →
          ∀ t : State, t.regs = Register.SEE.set ld1bBr.seeIndex s.regs → CycleExecReady t →
          ∀ u : State, u.regs = t.regs → u.mem = t.mem → u.events = t.events → CycleExecReady u →
          ∀ (seed : AccessDescriptor) (data : BitVec 8) (init : BitVec vl),
            let act := (load (pValue (pg x) p s.regs) (zt x) p
              (address (base x.rn t.regs, offset x.rm t.regs))
              (Mem.accSVEV2 .MemOp_LOAD false true true seed t.regs) data init).run
            DecoderOutcome act u ∧ CntdTerminal act u) :
    (⟨ld1bBrKey,ld1bBr⟩ : Pattern model).active q.word q.floor ∧
    (∃ e, lookup inventory ld1bBrKey = some e ∧ WordResult e q.word s) ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) s ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 q.word) s := by
  let mask := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8)) s.regs
  have early := gb10_ld1bBr_inactive_release (real := real) q x s eq sel ready phase latch matched
  by_cases bad : x.rm = 31#5
  · exact early (.inl bad)
  cases h : Forms.Sve.Mask.anyActive mask 8 with
  | false => exact early (.inr (.inl h))
  | true =>
    by_cases safe : x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false
    · obtain ⟨active,result⟩ := sve_selected_word q ld1bBr (by simp [patterns]) sel ready
      refine ⟨active,result,?_⟩
      rw [← eq]
      exact gb10_ld1bBr_transfer_release x s ready phase latch matched h safe (go bad h safe)
    · have sp : x.rn.toNat = 31 := Classical.byContradiction fun ne => safe (.inl ne)
      have fail : LdstKit.spBad s.regs = true := by
        cases e : LdstKit.spBad s.regs
        · exact False.elim (safe (.inr e))
        · rfl
      exact early (.inr (.inr ⟨sp,fail⟩))

end IsaWitness.Chip.GB10
end
