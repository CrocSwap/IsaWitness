/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.TraceMem
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Site
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Static0
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Static1
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Static2
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Static3
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Static4
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Static5
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Static6
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Static7
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Static8
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Static9
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.StaticSys
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.FrameNext
/-!
# `Release.TwoRun.CalleeSummary.DecRef.Words`: the trace words' static facts (D2309 C3)

`dec_static`, `nonRaiser`, `notEret`: the 46 words. `region`: each word is in one of the two code
images; `pcAt_code`: the word at `pcAt k` is there, fetch-backed, low and aligned.
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
namespace IsaWitness.Release.TwoRun.CalleeSummary.DecRef
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
set_option linter.unusedSectionVars false
set_option autoImplicit false



open IsaWitness.Release.Export.CardNoRetry IsaWitness.Release.Export.CardNoRetryG

theorem dec_static (k : Nat) (hk : k < fastLen) : LineCert.WordStatic (words k) :=
  match k, hk with
  | 0, _ => static_0
  | 1, _ => static_1
  | 2, _ => static_2
  | 3, _ => static_3
  | 4, _ => static_4
  | 5, _ => static_5
  | 6, _ => static_6
  | 7, _ => static_7
  | 8, _ => static_8
  | 9, _ => static_9
  | 10, _ => static_10
  | 11, _ => static_11
  | 12, _ => static_12
  | 13, _ => static_13
  | 14, _ => static_14
  | 15, _ => static_15
  | 16, _ => static_16
  | 17, _ => static_17
  | 18, _ => static_18
  | 19, _ => static_19
  | 20, _ => static_20
  | 21, _ => static_21
  | 22, _ => static_22
  | 23, _ => static_23
  | 24, _ => static_24
  | 25, _ => static_25
  | 26, _ => static_26
  | 27, _ => static_27
  | 28, _ => static_28
  | 29, _ => static_29
  | 30, _ => static_30
  | 31, _ => static_31
  | 32, _ => static_32
  | 33, _ => static_33
  | 34, _ => static_34
  | 35, _ => static_35
  | 36, _ => static_36
  | 37, _ => static_37
  | 38, _ => static_38
  | 39, _ => static_39
  | 40, _ => static_40
  | 41, _ => static_41
  | 42, _ => static_42
  | 43, _ => static_43
  | 44, _ => static_44
  | 45, _ => static_45
  | k + 46, hk => by simp only [fastLen] at hk; omega

theorem nonRaiser (k : Nat) (hk : k < fastLen) : NonRaiserWord (words k) = true :=
  match k, hk with
  | 0, _ => by decide +kernel
  | 1, _ => by decide +kernel
  | 2, _ => by decide +kernel
  | 3, _ => by decide +kernel
  | 4, _ => by decide +kernel
  | 5, _ => by decide +kernel
  | 6, _ => by decide +kernel
  | 7, _ => by decide +kernel
  | 8, _ => by decide +kernel
  | 9, _ => by decide +kernel
  | 10, _ => by decide +kernel
  | 11, _ => by decide +kernel
  | 12, _ => by decide +kernel
  | 13, _ => by decide +kernel
  | 14, _ => by decide +kernel
  | 15, _ => by decide +kernel
  | 16, _ => by decide +kernel
  | 17, _ => by decide +kernel
  | 18, _ => by decide +kernel
  | 19, _ => by decide +kernel
  | 20, _ => by decide +kernel
  | 21, _ => by decide +kernel
  | 22, _ => by decide +kernel
  | 23, _ => by decide +kernel
  | 24, _ => by decide +kernel
  | 25, _ => by decide +kernel
  | 26, _ => by decide +kernel
  | 27, _ => by decide +kernel
  | 28, _ => by decide +kernel
  | 29, _ => by decide +kernel
  | 30, _ => by decide +kernel
  | 31, _ => by decide +kernel
  | 32, _ => by decide +kernel
  | 33, _ => by decide +kernel
  | 34, _ => by decide +kernel
  | 35, _ => by decide +kernel
  | 36, _ => by decide +kernel
  | 37, _ => by decide +kernel
  | 38, _ => by decide +kernel
  | 39, _ => by decide +kernel
  | 40, _ => by decide +kernel
  | 41, _ => by decide +kernel
  | 42, _ => by decide +kernel
  | 43, _ => by decide +kernel
  | 44, _ => by decide +kernel
  | 45, _ => by decide +kernel
  | k + 46, hk => by simp only [fastLen] at hk; omega

theorem notEret (k : Nat) (hk : k + 1 < fastLen) : (words k).extractLsb' 12 20 ≠ eretTop :=
  match k, hk with
  | 0, _ => by decide +kernel
  | 1, _ => by decide +kernel
  | 2, _ => by decide +kernel
  | 3, _ => by decide +kernel
  | 4, _ => by decide +kernel
  | 5, _ => by decide +kernel
  | 6, _ => by decide +kernel
  | 7, _ => by decide +kernel
  | 8, _ => by decide +kernel
  | 9, _ => by decide +kernel
  | 10, _ => by decide +kernel
  | 11, _ => by decide +kernel
  | 12, _ => by decide +kernel
  | 13, _ => by decide +kernel
  | 14, _ => by decide +kernel
  | 15, _ => by decide +kernel
  | 16, _ => by decide +kernel
  | 17, _ => by decide +kernel
  | 18, _ => by decide +kernel
  | 19, _ => by decide +kernel
  | 20, _ => by decide +kernel
  | 21, _ => by decide +kernel
  | 22, _ => by decide +kernel
  | 23, _ => by decide +kernel
  | 24, _ => by decide +kernel
  | 25, _ => by decide +kernel
  | 26, _ => by decide +kernel
  | 27, _ => by decide +kernel
  | 28, _ => by decide +kernel
  | 29, _ => by decide +kernel
  | 30, _ => by decide +kernel
  | 31, _ => by decide +kernel
  | 32, _ => by decide +kernel
  | 33, _ => by decide +kernel
  | 34, _ => by decide +kernel
  | 35, _ => by decide +kernel
  | 36, _ => by decide +kernel
  | 37, _ => by decide +kernel
  | 38, _ => by decide +kernel
  | 39, _ => by decide +kernel
  | 40, _ => by decide +kernel
  | 41, _ => by decide +kernel
  | 42, _ => by decide +kernel
  | 43, _ => by decide +kernel
  | 44, _ => by decide +kernel
  | k + 45, hk => by simp only [fastLen] at hk; omega

theorem region (k : Nat) (hk : k < fastLen) :
    (4 * idx k + 3 < decLen ∧ CodeFetchView.codeWord (imgDec (4 * idx k)) (imgDec (4 * idx k + 1))
      (imgDec (4 * idx k + 2)) (imgDec (4 * idx k + 3)) = words k) ∨
    (kMf ≤ idx k ∧ 4 * (idx k - kMf) + 3 < mfLen ∧
      CodeFetchView.codeWord (imgMf (4 * (idx k - kMf))) (imgMf (4 * (idx k - kMf) + 1))
        (imgMf (4 * (idx k - kMf) + 2)) (imgMf (4 * (idx k - kMf) + 3)) = words k) :=
  match k, hk with
  | 0, _ => by decide +kernel
  | 1, _ => by decide +kernel
  | 2, _ => by decide +kernel
  | 3, _ => by decide +kernel
  | 4, _ => by decide +kernel
  | 5, _ => by decide +kernel
  | 6, _ => by decide +kernel
  | 7, _ => by decide +kernel
  | 8, _ => by decide +kernel
  | 9, _ => by decide +kernel
  | 10, _ => by decide +kernel
  | 11, _ => by decide +kernel
  | 12, _ => by decide +kernel
  | 13, _ => by decide +kernel
  | 14, _ => by decide +kernel
  | 15, _ => by decide +kernel
  | 16, _ => by decide +kernel
  | 17, _ => by decide +kernel
  | 18, _ => by decide +kernel
  | 19, _ => by decide +kernel
  | 20, _ => by decide +kernel
  | 21, _ => by decide +kernel
  | 22, _ => by decide +kernel
  | 23, _ => by decide +kernel
  | 24, _ => by decide +kernel
  | 25, _ => by decide +kernel
  | 26, _ => by decide +kernel
  | 27, _ => by decide +kernel
  | 28, _ => by decide +kernel
  | 29, _ => by decide +kernel
  | 30, _ => by decide +kernel
  | 31, _ => by decide +kernel
  | 32, _ => by decide +kernel
  | 33, _ => by decide +kernel
  | 34, _ => by decide +kernel
  | 35, _ => by decide +kernel
  | 36, _ => by decide +kernel
  | 37, _ => by decide +kernel
  | 38, _ => by decide +kernel
  | 39, _ => by decide +kernel
  | 40, _ => by decide +kernel
  | 41, _ => by decide +kernel
  | 42, _ => by decide +kernel
  | 43, _ => by decide +kernel
  | 44, _ => by decide +kernel
  | 45, _ => by decide +kernel
  | k + 46, hk => by simp only [fastLen] at hk; omega

theorem mf_split (e : Ent) (j : Nat) :
    e.b + entry + BitVec.ofNat 64 (4 * (kMf + j)) = e.b + mfEntry + BitVec.ofNat 64 (4 * j) := by
  rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.add_assoc entry,
    show entry + BitVec.ofNat 64 (4 * kMf) = mfEntry by decide]
  rw [← BitVec.add_assoc]

/-- The word at `pcAt k`: in a code image, fetch-backed, low and aligned. -/
theorem pcAt_code {e : Ent} (hok : e.Ok) {s0 u : State} {m : Nat} (hInv : Inv e s0 m u)
    (k : Nat) (hk : k < fastLen) :
    ∃ e0 e1 e2 e3 : BitVec 8, CodeFetchView.codeWord e0 e1 e2 e3 = words k ∧
      CodeFetchView.CodeAtPC (seeReset u) (e.pcAt k) e0 e1 e2 e3 ∧
      Step.FetchBacked (seeReset u) (e.pcAt k) ∧ (e.pcAt k).getLsbD 55 = false ∧
      (e.pcAt k).toNat % 4 = 0 := by
  have hp : e.pcAt k = e.b + entry + BitVec.ofNat 64 (4 * idx k) := by
    simp only [Ent.pcAt, hk, ↓reduceIte]
  have hbd : 4 * idx k < 0x473e08 - 0x2bfea4 := by
    rcases region k hk with h | h
    · have : decLen = 320 := rfl
      omega
    · have : mfLen = 120 := rfl
      have : kMf = 50761 := rfl
      omega
  have hal : (e.pcAt k).toNat % 4 = 0 := by
    have hb := hok.bLo
    have ha := hok.bAl
    have h0 : entry.toNat = 0x2bfea4 := rfl
    have h1 : (BitVec.ofNat 64 (4 * idx k)).toNat = 4 * idx k := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    have h2 : (e.b + entry).toNat = e.b.toNat + 0x2bfea4 := by
      rw [BitVec.toNat_add, h0]
      exact Nat.mod_eq_of_lt (by omega)
    have h3 : (e.b + entry + BitVec.ofNat 64 (4 * idx k)).toNat =
        e.b.toNat + 0x2bfea4 + 4 * idx k := by
      rw [BitVec.toNat_add, h2, h1]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hp, h3]
    omega
  rcases region k hk with ⟨hl, hw⟩ | ⟨hm, hl, hw⟩
  · refine ⟨_, _, _, _, hw, ?_, ?_, ?_, hal⟩
    · rw [hp]; exact hInv.codeDec.codeAt hl
    · rw [hp]; exact hInv.codeDec.backed (by omega)
    · rw [hp]; exact codeDec_low hok _ (by omega)
  · have hp' : e.pcAt k = e.b + mfEntry + BitVec.ofNat 64 (4 * (idx k - kMf)) := by
      rw [hp, ← mf_split e, Nat.add_sub_cancel' hm]
    refine ⟨_, _, _, _, hw, ?_, ?_, ?_, hal⟩
    · rw [hp']; exact hInv.codeMf.codeAt hl
    · rw [hp']; exact hInv.codeMf.backed (by omega)
    · rw [hp']; exact codeMf_low hok _ (by omega)

end IsaWitness.Release.TwoRun.CalleeSummary.DecRef
