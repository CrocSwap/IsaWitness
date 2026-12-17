/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.FetchViewKeep
public import IsaWitness.Release.Export.LtbCt0View
public import IsaWitness.Release.Export.SveV1Closed

/-!
# `Release.TwoRun.FetchViewKeepWitness`: the hypotheses of `fetch_viewKeep` at a real fetch

`fetch_viewKeep_witness`: at the CT0 witness state `LtbCt0Witness.stK true` (PC `0x80`, the
card's first code word) the fetch walk has its single allowed result `(pa, upd)` (from the
fetchable PA `codeByte_stK`), `ReadDescDisjoint` holds (`readDescDisjoint_stK`), and the fetch's
end state `t` (registers `fetchInstrRegs`, the walk's leaf update applied to memory) meets every
hypothesis of `FetchViewKeep.fetch_viewKeep` together. Non-vacuity of the T6 (3) G1 lemma.
-/

@[expose] public section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Step.TwoRun (fetchInstrRegs fetchInstrGp)
open IsaWitness.Std.UserView (fetchAccess)
open IsaWitness.Release.TwoRun
namespace IsaWitness.Release.TwoRun.FetchViewKeepWitness
set_option autoImplicit false

local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier

/-- **The hypotheses of `fetch_viewKeep` hold together at the fetch from `stK true`.** -/
theorem fetch_viewKeep_witness :
    ∃ (s t : State) (c : Cfg) (pa : Nat) (upd : Option LeafUpdate),
      IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint s ∧
      cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c ∧
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd) ∧
      t.regs = fetchInstrRegs s.regs
        (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC)) ∧
      t.mem = applyUpdate c.ee s.mem upd := by
  let s := IsaWitness.Release.Export.LtbCt0Witness.stK true
  have hpc : s.regs._PC = BitVec.ofNat 64 0x80 := by
    show (IsaWitness.Release.Export.LtbCt0Witness.stK true).regs._PC = _
    rw [IsaWitness.Release.Export.LtbCt0Witness.regs_stK,
      IsaWitness.Release.Export.LtbCt0Witness.pc]
  have hf := (IsaWitness.Release.Export.LtbCt0Witness.codeByte_stK true 0x80 (by decide)
    (by decide)).2
  rw [← hpc] at hf
  have k0 : ViewKeep.ViewKeep s { s with regs := fetchInstrRegs s.regs none } :=
    (CycleRegFrame.bookKeep_fetchInstr s none).viewKeep
  unfold el0FetchPA? at hf
  cases hcf : cfgAt (IsaWitness.Release.Export.LtbCt0Witness.stK true) s.regs._PC with
  | none => simp [hcf] at hf
  | some c =>
    cases hok : okResult (translate c (memOf (IsaWitness.Release.Export.LtbCt0Witness.stK true))
        { fetch := true, read := false, write := false, aligned := true } s.regs._PC) with
    | none => simp [hcf, hok] at hf
    | some p =>
      obtain ⟨pa, upd⟩ := p
      let r := fetchInstrRegs s.regs (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC))
      let m := applyUpdate c.ee s.mem upd
      exact ⟨s, { s with regs := r, mem := m }, c, pa, upd,
        IsaWitness.Release.Export.LtbCt0Witness.readDescDisjoint_stK true,
        by rw [k0.cfg]; exact hcf, hok, rfl, rfl⟩

end IsaWitness.Release.TwoRun.FetchViewKeepWitness
