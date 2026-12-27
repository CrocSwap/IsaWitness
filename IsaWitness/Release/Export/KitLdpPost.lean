/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Release.Export.KitLdpPostDefs
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.EntryProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.FetchProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SeeProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SvcDecoded
public import IsaWitness.Cycle.Interface.InstrCycle
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Release.Export.Assumptions.Premises
public import IsaWitness.Release.Export.SvebLdp

/-!
# `Release.Export.KitLdpPost`: the 64-bit post-index load pair, one instruction (D1999; kit L3.4)

`ldp Xt, Xt2, [Xn|SP], #imm` (`LdpPost`, `sf = 1`, no writeback overlap `ovWB`, `Xt ≠ Xt2`,
`FEAT_LSE2`): after the decode prefix and the branch-target check, the program draws the access
descriptor, reads the base (`SP_EL0` for `Rn = 31`, after the SP alignment check `spCheckProg`,
whose fault is excluded by hypothesis: reviewer-3 S4/L4), does ONE paired 16-byte read AT THE BASE
(post-index), writes `Xt` and `Xt2` from its halves, writes the base back as `base + imm`
(`setBase`), and runs the SPE tail (`postRegs`). As `SvebLdpStep.ldp_instr`: the read call's
outcome is a hypothesis.
-/

@[expose] public noncomputable section
open IsaWitness.Release.Export.SvebM1b
namespace IsaWitness.Release.Export.KitLdpPost
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Forms.Impl IsaWitness.Release.Export.SvebM1b
set_option autoImplicit false

theorem run_baseProg (Rn : BitVec 5) (s : State)
    (hsp : Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad s.regs = false) : ∃ s',
    (∀ k, (IsaWitness.Forms.Impl.LdstKit.baseProg Rn k).run s = (k (baseVal Rn s.regs)).run s') ∧
      s'.regs = s.regs ∧ s'.mem = s.mem := by
  by_cases h : Rn.toNat = 31
  · obtain ⟨s1, h1, r1, m1⟩ := run_bump 1352 s
    obtain ⟨s2, h2, r2, m2⟩ :=
      run_skip (fun r => IsaWitness.Forms.Impl.LdstKit.regime0Sites r ++ [667]) s1
    have e2 : s2.regs = s.regs := r2.trans r1
    refine ⟨s2, fun k => ?_, e2, m2.trans m1⟩
    have hb : IsaWitness.Forms.Impl.LdstKit.spBad s2.regs = false := by rw [e2]; exact hsp h
    unfold IsaWitness.Forms.Impl.LdstKit.baseProg IsaWitness.Forms.Impl.LdstKit.spCheckProg
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), h1, h2, run_test, hb]
    simp only [Bool.false_eq_true, ite_false]
    rw [run_peek, e2]
    simp only [baseVal, h, ite_true]
  · refine ⟨s, fun k => ?_, rfl, rfl⟩
    unfold IsaWitness.Forms.Impl.LdstKit.baseProg
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), run_peek]
    simp only [baseVal, h, ite_false]

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

end IsaWitness.Release.Export.KitLdpPost
end
