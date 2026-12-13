/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! Vector-length calls reached by the profiling census. The decoding tables in
`SimdLength` prove the two rounding loops once for all legal request and maximum pairs.
The current-length proofs supply those inputs from the model's four-bit control fields,
including callers in exception paths above EL0. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength

namespace IsaWitness.Std.Census
set_option autoImplicit false
set_option maxHeartbeats 4000000

private theorem required_nonstreaming_run (s : State) (i : Nat) (hi : i < 16)
    (hm : ValidImplementedVectorLength (maximumNonStreamingVectorLength s.regs)) :
    (do let vl ← ImplementedSVEVectorLength ((i + 1) * 128 : Int)
        __ArmCertRequireVectorLength vl : SailM Int) s =
      .ok (roundedLength ((i + 1) * 128 : Int) (maximumNonStreamingVectorLength s.regs)) s := by
  simp [bind, EStateM.bind, implementedNonStreaming_run s i hi hm, require_run,
    roundedLength_valid]

private theorem required_streaming_run (s : State) (i : Nat) (hi : i < 16)
    (hm : ValidImplementedVectorLength (Register.__max_implemented_smeveclen.get s.regs)) :
    (do let vl ← ImplementedSMEVectorLength ((i + 1) * 128 : Int)
        __ArmCertRequireVectorLength vl : SailM Int) s =
      .ok (roundedLength ((i + 1) * 128 : Int) (Register.__max_implemented_smeveclen.get s.regs)) s
          := by
  simp [bind, EStateM.bind, implementedStreaming_run s i hi hm, require_run,
    roundedLength_valid]

omit hMF in
private def readLength (stream : Bool) : SailM Int :=
  if stream then CurrentSVL_read () else CurrentNSVL_read ()

omit hMF in
private def requireImplementedLength (stream : Bool) (requested : Int) : SailM Int := do
  let vl ← if stream then ImplementedSMEVectorLength requested else
      ImplementedSVEVectorLength requested
  __ArmCertRequireVectorLength vl

private theorem require_implemented_length_ok (stream : Bool) (s : State) (i : Nat) (hi : i < 16)
    (valid : ImplementationParametersWellFormed s.regs)
    (sme : stream = true → featureAt s.regs .FEAT_SME = true) :
    ∃ v, ValidImplementedVectorLength v ∧
      requireImplementedLength stream ((i + 1) * 128 : Int) s = .ok v s := by
  cases stream
  · exact ⟨_, roundedLength_valid _ _, required_nonstreaming_run s i hi valid.1⟩
  · exact ⟨_, roundedLength_valid _ _, required_streaming_run s i hi (valid.2 (sme rfl))⟩

private theorem length_eq_el3 (stream : Bool) (s : State) (he : s.regs.PSTATE.EL = EL3) :
    readLength stream s =
      requireImplementedLength stream (((len3 stream s.regs).toNat + 1) * 128)
        (bumpState (if stream then 606 else 602) s) := by
  cases stream <;>
    simp [readLength, requireImplementedLength, CurrentNSVL_read, CurrentSVL_read, len3, he, bind,
        EStateM.bind,
      PreSail.readReg_apply, occLabel_run, PreSail.undefined_int_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get, Regime.pure_apply, Regime.bump_regs, EL0, EL1, EL2, EL3] <;>
          rfl

private theorem length_eq_el2 (stream : Bool) (s : State) (he : s.regs.PSTATE.EL = EL2)
    (h32 : Regime.noAArch32Above s.regs) :
    readLength stream s =
      requireImplementedLength stream
        (((if hasEL3 s.regs then min (len2 stream s.regs).toNat (len3 stream s.regs).toNat
           else (len2 stream s.regs).toNat) + 1) * 128)
        (bumpState (if stream then 606 else 602) s) := by
  have hLevel (site : Nat) : HaveEL EL3 (bumpState site s) = .ok (hasEL3 s.regs) (bumpState site s)
      := by
    rw [Regime.haveEL_run, Regime.bump_regs, haveEL3_eq _ h32]
  have hs := hLevel 606
  have hn := hLevel 602
  simp only [EL3] at hs hn
  cases stream <;> cases h3 : hasEL3 s.regs <;>
    simp [readLength, requireImplementedLength, CurrentNSVL_read, CurrentSVL_read, len2, len3, he,
        h3, hs, hn,
      bind, EStateM.bind, PreSail.readReg_apply, occLabel_run, PreSail.undefined_int_at,
          PreSail.chooseAt,
      get, getThe, MonadStateOf.get, EStateM.get, Regime.pure_apply, Regime.bump_regs, EL0, EL1,
          EL2, EL3, ← intCastMin] <;> rfl

private theorem length_eq_el1 (stream : Bool) (s : State) (he : s.regs.PSTATE.EL = EL1)
    (h32 : Regime.noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    let ge := if el2At s.regs then min (len1 stream s.regs).toNat (len2 stream s.regs).toNat
              else (len1 stream s.regs).toNat
    let i := if hasEL3 s.regs then min ge (len3 stream s.regs).toNat else ge
    readLength stream s = requireImplementedLength stream ((i + 1) * 128)
      (BtiStep.bumpsState (el2Sites s.regs) (bumpState (if stream then 606 else 602) s)) := by
  have hEl2 (site : Nat) :
      EL2Enabled () (bumpState site s) = .ok (el2At s.regs) (BtiStep.bumpsState (el2Sites s.regs)
          (bumpState site s)) :=
    el2Query_run _ (by rw [Regime.bump_regs]; exact h32) (by rw [Regime.bump_regs]; exact h64)
  have hLevel (site : Nat) :
      HaveEL EL3 (BtiStep.bumpsState (el2Sites s.regs) (bumpState site s)) =
        .ok (hasEL3 s.regs) (BtiStep.bumpsState (el2Sites s.regs) (bumpState site s)) := by
    rw [Regime.haveEL_run, BtiStep.bumpsState_regs, Regime.bump_regs, haveEL3_eq _ h32]
  have hs := hLevel 606
  have hn := hLevel 602
  simp only [EL3] at hs hn
  cases stream <;> cases h2 : el2At s.regs <;> cases h3 : hasEL3 s.regs <;>
    simp [readLength, requireImplementedLength, CurrentNSVL_read, CurrentSVL_read, len1, len2, len3,
        he,
      h2, h3, hEl2, hs, hn, bind, EStateM.bind, PreSail.readReg_apply, occLabel_run,
          PreSail.undefined_int_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, Regime.pure_apply,
          Regime.bump_regs,
      BtiStep.bumpsState_regs, EL0, EL1, EL2, EL3, ← intCastMin] <;> rfl

private theorem vector_length_mode_ok (stream : Bool) (s : State)
    (h32 : Regime.noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (valid : ImplementationParametersWellFormed s.regs)
    (sme : stream = true → featureAt s.regs .FEAT_SME = true) :
    ∃ v t, ValidImplementedVectorLength v ∧ readLength stream s = .ok v t := by
  rcases Regime.bit2_cases s.regs.PSTATE.EL with he | he | he | he
  · cases stream
    · exact ⟨_, _, roundedLength_valid _ _, currentNSVL_run s he h32 h64 valid⟩
    · exact ⟨_, _, roundedLength_valid _ _, currentSVL_run s he h32 h64 valid (sme rfl)⟩
  · rw [length_eq_el1 stream s he h32 h64]
    let ge := if el2At s.regs then min (len1 stream s.regs).toNat (len2 stream s.regs).toNat
              else (len1 stream s.regs).toNat
    have hGe : ge < 16 := by
      have hLen : (len1 stream s.regs).toNat < 16 := (len1 stream s.regs).isLt
      dsimp [ge]
      split
      · exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) hLen
      · exact hLen
    have hi : (if hasEL3 s.regs then min ge (len3 stream s.regs).toNat else ge) < 16 := by
      split
      · exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) hGe
      · exact hGe
    have hr := require_implemented_length_ok stream
      (BtiStep.bumpsState (el2Sites s.regs) (bumpState (if stream then 606 else 602) s)) _ hi
      (by rwa [BtiStep.bumpsState_regs, Regime.bump_regs])
      (by rwa [BtiStep.bumpsState_regs, Regime.bump_regs])
    obtain ⟨v, hv, h⟩ := hr
    exact ⟨v, _, hv, h⟩
  · rw [length_eq_el2 stream s he h32]
    have hLen : (len2 stream s.regs).toNat < 16 := (len2 stream s.regs).isLt
    have hi : (if hasEL3 s.regs then min (len2 stream s.regs).toNat (len3 stream s.regs).toNat
               else (len2 stream s.regs).toNat) < 16 := by
      split
      · exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) hLen
      · exact hLen
    obtain ⟨v, hv, h⟩ := require_implemented_length_ok stream (bumpState (if stream then 606 else
        602) s) _ hi
      (by rwa [Regime.bump_regs]) (by rwa [Regime.bump_regs])
    exact ⟨v, _, hv, h⟩
  · rw [length_eq_el3 stream s he]
    obtain ⟨v, hv, h⟩ := require_implemented_length_ok stream (bumpState (if stream then 606 else
        602) s) _
      (len3 stream s.regs).isLt (by rwa [Regime.bump_regs]) (by rwa [Regime.bump_regs])
    exact ⟨v, _, hv, h⟩

theorem currentNSVL_valid (s : State) (h32 : Regime.noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) (valid : ImplementationParametersWellFormed
        s.regs) :
    ∃ v t, ValidImplementedVectorLength v ∧ CurrentNSVL_read () s = .ok v t :=
  vector_length_mode_ok false s h32 h64 valid (by simp)

theorem currentSVL_valid (s : State) (h32 : Regime.noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) (valid : ImplementationParametersWellFormed
        s.regs)
    (sme : featureAt s.regs .FEAT_SME = true) :
    ∃ v t, ValidImplementedVectorLength v ∧ CurrentSVL_read () s = .ok v t :=
  vector_length_mode_ok true s h32 h64 valid (fun _ => sme)

theorem currentVL_valid (s : State) (h32 : Regime.noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) (valid : ImplementationParametersWellFormed
        s.regs) :
    ∃ v t, ValidImplementedVectorLength v ∧ CurrentVL_read () s = .ok v t := by
  obtain ⟨v, t, hv, h⟩ := currentNSVL_valid s h32 h64 valid
  cases fs : featureAt s.regs .FEAT_SME
  · exact ⟨v, t, hv, by
      simp [CurrentVL_read, HaveSME, feature_run, fs, bind, EStateM.bind, Regime.pure_apply, h,
          require_run v t hv]⟩
  · rcases Regime.bit1_cases s.regs.PSTATE.SM with hs | hs
    · exact ⟨v, t, hv, by
        simp [CurrentVL_read, HaveSME, feature_run, fs, hs, bind, EStateM.bind,
            PreSail.readReg_apply,
          Regime.pure_apply, h, require_run v t hv]⟩
    · obtain ⟨sv, st, hsv, hr⟩ := currentSVL_valid s h32 h64 valid fs
      exact ⟨sv, st, hsv, by
        simp [CurrentVL_read, HaveSME, feature_run, fs, hs, bind, EStateM.bind,
            PreSail.readReg_apply,
          Regime.pure_apply, hr, require_run sv st hsv]⟩

theorem valid_vector_length_bounds (n : Int) (h : ValidImplementedVectorLength n) :
    128 ≤ n ∧ n ≤ 2048 := by
  simp only [ValidImplementedVectorLength, List.mem_cons, List.not_mem_nil, or_false] at h
  omega

private theorem fdiv_eq_tdiv_of_nonneg (n m : Int) (hn : 0 ≤ n) (hm : 0 ≤ m) :
    fdiv_int n m = n.tdiv m := by
  have hx : (n <b 0) = false := decide_eq_false (by omega : ¬ n < 0)
  have hy : (m <b 0) = false := decide_eq_false (by omega : ¬ m < 0)
  simp [fdiv_int, hx, hy]

theorem za_upper_index_bounds (svl maximum idx : Int) (hmax : ValidImplementedVectorLength maximum)
    (hidx : idx ∈ [((Sail.Int.toNatChecked svl : Int) / 8):fdiv_int maximum 8 - 1:1]i) :
    0 ≤ idx ∧ idx < 256 := by
  obtain ⟨hlo, hhi⟩ := valid_vector_length_bounds maximum hmax
  have hn : 0 ≤ maximum := by omega
  rw [fdiv_eq_tdiv_of_nonneg maximum 8 hn (by decide), Int.tdiv_eq_ediv_of_nonneg hn] at hidx
  simp only [Membership.mem, show (1 : Int) > 0 from by decide, ite_true, Int.emod_one, and_true]
      at hidx
  omega


end IsaWitness.Std.Census
