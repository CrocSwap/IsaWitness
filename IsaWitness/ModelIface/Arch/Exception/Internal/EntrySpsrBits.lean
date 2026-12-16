/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch

/-!
# `Arch.Exception.Internal.EntrySpsrBits`: the SPSR an exception entry saves carries DIT and SSBS

Thin interface for CertiFFI (l6-prove; as `EntrySpsrBtype`): moved verbatim from phasec
`Generic/Card/LessThanBit/ResumeUser.lean` (F4: `psr_dit`, `psr_ssbs`, `entrySpsr_bit`), exported
by `Arch.Export.EntrySpsrBits`: the entry PSR has `PSTATE.DIT` in bit 24 and `PSTATE.SSBS` in
bit 12 (zero without the feature), and the saved SPSR keeps every bit outside 2, 3, 10, 11.
-/

@[expose] public section
set_option autoImplicit false
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception
namespace IsaWitness.ModelIface.Arch.EntrySpsrBits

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

private def bitF (k : Nat) (x : BitVec 64) := x.extractLsb' k 1

private theorem bitF_update (x : BitVec 64) (k i n : Nat) (y : BitVec n) (hk : k < 64)
    (h : i + n ≤ k ∨ k + 1 ≤ i) :
    bitF k (Sail.BitVec.updateSubrange' x i n y) = bitF k x := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have small : k + j < 64 := by omega
  simp only [bitF, Sail.BitVec.updateSubrange', BitVec.getLsbD_extractLsb', hj,
    decide_true, Bool.true_and, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, small]
  by_cases he : k + j < i
  · simp [he]
  · have ho : ¬k + j - i < n := by omega
    simp [he, ho, BitVec.getLsbD_of_ge y _ (by omega : n ≤ k + j - i)]

private theorem bitF_cond (x : BitVec 64) (k i n : Nat) (y : BitVec n) (p : Prop) [Decidable p]
    (hk : k < 64) (h : i + n ≤ k ∨ k + 1 ≤ i) :
    bitF k (if p then Sail.BitVec.updateSubrange' x i n y else x) = bitF k x := by
  split
  · exact bitF_update x k i n y hk h
  · rfl

private theorem bitF_set (x : BitVec 64) (k : Nat) (y : BitVec 1) (hk : k < 64) :
    bitF k (Sail.BitVec.updateSubrange' x k 1 y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have he : ¬k + j < k := by omega
  have small : k + j < 64 := by omega
  simp only [bitF, Sail.BitVec.updateSubrange', BitVec.getLsbD_extractLsb', hj,
    decide_true, Bool.true_and, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, small,
    Nat.add_sub_cancel_left, he]
  simp [hj, show j < 64 by omega]

private theorem bit1_access (b : BitVec 1) : BitVec.access b 0 = b := by
  revert b; decide

private theorem bitF_zeros24 : bitF 24 (Zeros (n := 64)) = 0#1 := by decide
private theorem bitF_zeros12 : bitF 12 (Zeros (n := 64)) = 0#1 := by decide

/-- (F4, Doug's CardFrame yes 21:05Z) The PSR an AArch64 exception entry saves carries
`PSTATE.DIT` in bit 24 when FEAT_DIT is implemented, and zero there otherwise. -/
theorem psr_dit [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts] (s : State)
    (hRW : s.regs.PSTATE.nRW = 0#1) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (psr : BitVec 64) (hp : Query (GetPSRFromPSTATE .AArch64_NonDebugState 64) s psr) :
    psr.extractLsb' 24 1 =
      (if featureAt s.regs .FEAT_DIT then s.regs.PSTATE.DIT else 0#1) := by
  have hMode : UsingAArch32 () s = .ok false s :=
    IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts.usingAArch32_run s hRW h64
  simp [Query, GetPSRFromPSTATE, bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply,
    hMode, hRW, HavePANExt, HaveMTEExt, HaveGCS, HaveDITExt, HaveUAOExt, HaveFeatNMI,
    HaveSSBSExt, HaveBTIExt, sail_ite_apply', feature_run', factor_ok_ite, ArmFull.assert,
    PreSail.assert] at hp
  subst psr
  simp only [Sail.BitVec.update, Sail.BitVec.updateSubrange]
  show bitF 24 _ = _
  rcases hb : featureAt s.regs .FEAT_DIT <;>
    simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals repeat' first
    | (rw [bitF_set] <;> try decide)
    | (rw [bitF_cond] <;> try decide)
    | (rw [bitF_update] <;> try decide)
  all_goals first | exact bitF_zeros24 | rfl | (simp only [Bit]; exact bit1_access _)

/-- (F4) The PSR an AArch64 exception entry saves carries `PSTATE.SSBS` in bit 12 when FEAT_SSBS
is implemented, and zero there otherwise. -/
theorem psr_ssbs [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts] (s : State)
    (hRW : s.regs.PSTATE.nRW = 0#1) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (psr : BitVec 64) (hp : Query (GetPSRFromPSTATE .AArch64_NonDebugState 64) s psr) :
    psr.extractLsb' 12 1 =
      (if featureAt s.regs .FEAT_SSBS then s.regs.PSTATE.SSBS else 0#1) := by
  have hMode : UsingAArch32 () s = .ok false s :=
    IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts.usingAArch32_run s hRW h64
  simp [Query, GetPSRFromPSTATE, bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply,
    hMode, hRW, HavePANExt, HaveMTEExt, HaveGCS, HaveDITExt, HaveUAOExt, HaveFeatNMI,
    HaveSSBSExt, HaveBTIExt, sail_ite_apply', feature_run', factor_ok_ite, ArmFull.assert,
    PreSail.assert] at hp
  subst psr
  simp only [Sail.BitVec.update, Sail.BitVec.updateSubrange]
  show bitF 12 _ = _
  rcases hb : featureAt s.regs .FEAT_SSBS <;>
    simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals repeat' first
    | (rw [bitF_set] <;> try decide)
    | (rw [bitF_cond] <;> try decide)
    | (rw [bitF_update] <;> try decide)
  all_goals first | exact bitF_zeros12 | rfl | (simp only [Bit]; exact bit1_access _)

/-- (F4) An entry's saved SPSR keeps the saved PSR's bit `k` for `k ∉ {2, 3, 10, 11}` (the
`nvAdj` and BTYPE updates); used at `k = 24` (DIT) and `k = 12` (SSBS). -/
theorem entrySpsr_bit (q : EntryQ) (rec : ExceptionRecord) (d : EntryDraws) (k : Nat)
    (hk : k < 64) (h3 : k < 2 ∨ 4 ≤ k) (h10 : k < 10 ∨ 12 ≤ k) :
    (entrySpsr q rec d).extractLsb' k 1 = q.psr.extractLsb' k 1 := by
  show bitF k _ = bitF k _
  simp only [entrySpsr, Sail.BitVec.updateSubrange]
  split
  · rw [bitF_update _ _ _ _ _ hk (by omega)]
    split
    · rw [bitF_update _ _ _ _ _ hk (by omega)]
    · rfl
  · split
    · rw [bitF_update _ _ _ _ _ hk (by omega)]
    · rfl

end IsaWitness.ModelIface.Arch.EntrySpsrBits
