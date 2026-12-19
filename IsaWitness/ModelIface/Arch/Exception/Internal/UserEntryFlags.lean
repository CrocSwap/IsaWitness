/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.UserEntryFlags
public import IsaWitness.ModelIface.Arch.ModelFactsShims
import IsaWitness.ModelIface.Arch.Exception.Internal.A64Tail
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryReadRuns

public noncomputable section

/-! # User Lane L1 Arch Proof: `entrySpsrNzcv` (v10 `SavedFlags` + `EntryFlags`) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Kit.StepRuntime

namespace IsaWitness.ModelIface.Arch.Exception.Internal.UserEntryFlags
set_option autoImplicit false

private def savedFlags (x : BitVec 64) := x.extractLsb' 28 4

private theorem factor_ok_ite {ε σ α : Type} (c : Prop) [Decidable c] (a b : α) (s : σ) :
    (if c then (EStateM.Result.ok a s : EStateM.Result ε σ α) else .ok b s) =
      .ok (if c then a else b) s := by
  split <;> rfl

private theorem savedFlags_update (x : BitVec 64) (i n : Nat) (y : BitVec n)
    (h : i + n ≤ 28 ∨ 32 ≤ i) :
    savedFlags (Sail.BitVec.updateSubrange' x i n y) = savedFlags x := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have small : 28 + j < 64 := by omega
  simp only [savedFlags, Sail.BitVec.updateSubrange', BitVec.getLsbD_extractLsb', hj,
    decide_true, Bool.true_and, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, small]
  by_cases he : 28 + j < i
  · simp [he]
  · have ho : ¬28 + j - i < n := by omega
    simp [he, ho, BitVec.getLsbD_of_ge y _ (by omega : n ≤ 28 + j - i)]

private theorem savedFlags_cond (x : BitVec 64) (i n : Nat) (y : BitVec n) (p : Prop) [Decidable p]
    (h : i + n ≤ 28 ∨ 32 ≤ i) :
    savedFlags (if p then Sail.BitVec.updateSubrange' x i n y else x) = savedFlags x := by
  split
  · exact savedFlags_update x i n y h
  · rfl

private theorem savedFlags_set (x : BitVec 64) (y : BitVec 4) :
    savedFlags (Sail.BitVec.updateSubrange' x 28 4 y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have he : ¬28 + j < 28 := by omega
  have small : 28 + j < 64 := by omega
  simp only [savedFlags, Sail.BitVec.updateSubrange', BitVec.getLsbD_extractLsb', hj,
    decide_true, Bool.true_and, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, small,
    Nat.add_sub_cancel_left, he]
  simp [hj, show j < 64 by omega]

private theorem query_flags_of_ok [IsaWitness.ModelIface.ModelFacts.ForArch]
    (s : State) (hRW : s.regs.PSTATE.nRW = 0#1)
    (psr : BitVec 64) (hp : Query (GetPSRFromPSTATE .AArch64_NonDebugState 64) s psr) :
    savedFlags psr =
      s.regs.PSTATE.N +++ (s.regs.PSTATE.Z +++ (s.regs.PSTATE.C +++ s.regs.PSTATE.V)) := by
  have hMode : UsingAArch32 () s = .ok false s := by
    cases hu : UsingAArch32 () s with
    | error => simp only [Query, GetPSRFromPSTATE, bind, EStateM.bind, hu] at hp; cases hp
    | ok b t =>
      have hb := usingAArch32_val s t b hu
      rw [usingAArch32_state s t b hu, hb, hRW]
      rfl
  simp [Query, GetPSRFromPSTATE, bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply,
    hMode, hRW, HavePANExt, HaveMTEExt, HaveGCS, HaveDITExt, HaveUAOExt, HaveFeatNMI,
    HaveSSBSExt, HaveBTIExt, sail_ite_apply, factor_ok_ite, ArmFull.assert, PreSail.assert] at hp
  subst psr
  simp only [Sail.BitVec.update, Sail.BitVec.updateSubrange]
  repeat' first
    | rw [savedFlags_set]
    | (rw [savedFlags_cond]; case h => decide)
    | (rw [savedFlags_update]; case h => decide)

private theorem unpack_flags (x : BitVec 64) (a b c d : BitVec 1)
    (h : savedFlags x = a +++ (b +++ (c +++ d))) :
    x.extractLsb' 31 1 = a ∧ x.extractLsb' 30 1 = b ∧
    x.extractLsb' 29 1 = c ∧ x.extractLsb' 28 1 = d := by
  have e (i : Nat) (hi : i < 4) := congrArg (fun v : BitVec 4 => v.getLsbD i) h
  have h3 := e 3 (by decide)
  have h2 := e 2 (by decide)
  have h1 := e 1 (by decide)
  have h0 := e 0 (by decide)
  simp only [savedFlags, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] at h3 h2 h1 h0
  simp (config := {decide := true}) at h3 h2 h1 h0
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    obtain rfl : i = 0 := by omega
  all_goals simp_all

theorem facts_inst [IsaWitness.ModelIface.ModelFacts.ForArch] :
    IsaWitness.ModelIface.Arch.UserEntryFlags.Facts where
  entrySpsrNzcv := by
    intro s psr q rec d hRW hp he
    apply unpack_flags
    unfold entrySpsr Sail.BitVec.updateSubrange
    rw [savedFlags_cond _ _ _ _ _ (by decide), savedFlags_cond _ _ _ _ _ (by decide), he]
    exact query_flags_of_ok s hRW psr hp

end IsaWitness.ModelIface.Arch.Exception.Internal.UserEntryFlags
