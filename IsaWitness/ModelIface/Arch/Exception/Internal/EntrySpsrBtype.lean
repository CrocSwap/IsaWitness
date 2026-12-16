/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch

/-!
# `Arch.Exception.Internal.EntrySpsrBtype`: the SPSR an exception entry from EL0 saves carries BTYPE

Thin interface for CertiFFI (boss, thin-interface rework): moved verbatim from phasec
`Generic/Card/LessThanBit/ResumeUser.lean` (tworun P1, `psr_btype`, `entrySpsr_btype`), plus the
combined `entrySpsr_btype_zero` (exported by `Arch.Export.EntrySpsrBtype`): from an AArch64
state with `PSTATE.BTYPE = 0`, the SPSR saved by the entry has bits 11:10 zero, so ERET
restores BTYPE = 0.
-/

@[expose] public section
set_option autoImplicit false
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception
namespace IsaWitness.ModelIface.Arch.EntrySpsrBtype

private theorem sail_ite_apply' {α : Type} (c : Prop) [Decidable c] (a b : SailM α) (s : State) :
    (if c then a else b) s = if c then a s else b s := by
  split <;> rfl

private theorem feature_run' (f : Feature) (s : State) :
    IsFeatureImplemented f s = .ok (featureAt s.regs f) s := by
  simp [IsFeatureImplemented, featureAt, bind, EStateM.bind, PreSail.readReg_apply, pure,
      EStateM.pure]

private theorem factor_ok_ite {ε σ α : Type} (c : Prop) [Decidable c] (a b : α) (s : σ) :
    (if c then (EStateM.Result.ok a s : EStateM.Result ε σ α) else .ok b s) =
      .ok (if c then a else b) s := by
  split <;> rfl

private def btField (x : BitVec 64) := x.extractLsb' 10 2

private theorem btField_update (x : BitVec 64) (i n : Nat) (y : BitVec n)
    (h : i + n ≤ 10 ∨ 12 ≤ i) :
    btField (Sail.BitVec.updateSubrange' x i n y) = btField x := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have small : 10 + j < 64 := by omega
  simp only [btField, Sail.BitVec.updateSubrange', BitVec.getLsbD_extractLsb', hj,
    decide_true, Bool.true_and, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, small]
  by_cases he : 10 + j < i
  · simp [he]
  · have ho : ¬10 + j - i < n := by omega
    simp [he, ho, BitVec.getLsbD_of_ge y _ (by omega : n ≤ 10 + j - i)]

private theorem btField_cond (x : BitVec 64) (i n : Nat) (y : BitVec n) (p : Prop) [Decidable p]
    (h : i + n ≤ 10 ∨ 12 ≤ i) :
    btField (if p then Sail.BitVec.updateSubrange' x i n y else x) = btField x := by
  split
  · exact btField_update x i n y h
  · rfl

private theorem btField_set (x : BitVec 64) (y : BitVec 2) :
    btField (Sail.BitVec.updateSubrange' x 10 2 y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have he : ¬10 + j < 10 := by omega
  have small : 10 + j < 64 := by omega
  simp only [btField, Sail.BitVec.updateSubrange', BitVec.getLsbD_extractLsb', hj,
    decide_true, Bool.true_and, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, small,
    Nat.add_sub_cancel_left, he]
  simp [hj, show j < 64 by omega]

private theorem btField_zeros : btField (Zeros (n := 64)) = 0#2 := by decide

/-- The PSR an AArch64 exception entry saves carries `PSTATE.BTYPE` in bits 11:10 when FEAT_BTI is
implemented, and zero there otherwise. -/
theorem psr_btype [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts] (s : State)
    (hRW : s.regs.PSTATE.nRW = 0#1) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (psr : BitVec 64) (hp : Query (GetPSRFromPSTATE .AArch64_NonDebugState 64) s psr) :
    psr.extractLsb' 10 2 =
      (if featureAt s.regs .FEAT_BTI then s.regs.PSTATE.BTYPE else 0#2) := by
  have hMode : UsingAArch32 () s = .ok false s :=
    IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts.usingAArch32_run s hRW h64
  simp [Query, GetPSRFromPSTATE, bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply,
    hMode, hRW, feature_run', HavePANExt, HaveMTEExt, HaveGCS, HaveDITExt, HaveUAOExt, HaveFeatNMI,
    HaveSSBSExt, HaveBTIExt, sail_ite_apply', factor_ok_ite, ArmFull.assert,
    PreSail.assert] at hp
  subst psr
  simp only [Sail.BitVec.update, Sail.BitVec.updateSubrange]
  show btField _ = _
  rcases hb : featureAt s.regs .FEAT_BTI <;>
    simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals repeat' first
    | rw [btField_set]
    | (rw [btField_cond]; case h => decide)
    | (rw [btField_update]; case h => decide)
  all_goals exact btField_zeros

/-- An entry's saved SPSR has BTYPE zero when the PSR it saved does. -/
theorem entrySpsr_btype (q : EntryQ) (rec : ExceptionRecord) (d : EntryDraws)
    (h : q.psr.extractLsb' 10 2 = 0#2) : (entrySpsr q rec d).extractLsb' 10 2 = 0#2 := by
  show btField _ = _
  simp only [entrySpsr, Sail.BitVec.updateSubrange]
  split
  · rw [btField_set]
  · split
    · rw [btField_update _ _ _ _ (by decide)]; exact h
    · exact h

/-- **Combined.** From an AArch64 state (EL0 width, AArch64 EL0 implemented) with
`PSTATE.BTYPE = 0`,
the SPSR an exception entry saves from the PSR it read has BTYPE (bits 11:10) zero. -/
theorem entrySpsr_btype_zero [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts] (s : State)
    (hRW : s.regs.PSTATE.nRW = 0#1) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hbt : s.regs.PSTATE.BTYPE = 0#2) (q : EntryQ) (rec : ExceptionRecord) (d : EntryDraws)
    (hp : Query (GetPSRFromPSTATE .AArch64_NonDebugState 64) s q.psr) :
    (entrySpsr q rec d).extractLsb' 10 2 = 0#2 := by
  refine entrySpsr_btype q rec d ?_
  rw [psr_btype s hRW h64 q.psr hp, hbt]
  split <;> rfl

end IsaWitness.ModelIface.Arch.EntrySpsrBtype
