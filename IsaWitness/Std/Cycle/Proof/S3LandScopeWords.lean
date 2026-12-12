/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3Words
import all IsaWitness.Std.Cycle.Proof.S3Words

/-!
# A30 (words): the word tests on the encodings of the special forms (census A30, decision 283)

`ImpDefSysWord` on a SYS / SYSL / SYSP word is the `CRn ∈ {C11, C15}` test; `SysTagZeroWord` (DC GVA / GZVA,
decision 195; L1's copy of CertiFFI's word test) holds on a SYS word with `op1 = 3, CRn = C7, CRm = C4, op2 = 3 / 4`;
`LdxpOverlap128Word` holds on an LDXP / LDAXP word with `sz = 1` and `Rt = Rt2`. Bit-blasted as the forms' own
`field_*` lemmas.
-/

namespace IsaWitness.Std.Cycle.Proof

set_option autoImplicit false
set_option maxRecDepth 4096

@[expose] public section

/-- **DC GVA / DC GZVA** words (`SYS #3, C7, C4, #3 / #4, Xt`): out of L1's land scope (decision 195,
`SysTagZeroScope`). -/
def SysTagZeroWord (w : BitVec 32) : Bool :=
  (w &&& 0xFFFFFFE0#32 == 0xD50B7460#32) || (w &&& 0xFFFFFFE0#32 == 0xD50B7480#32)

/-- The 13-bit prefix of a SYS (6817), SYSL (6821) or SYSP (6825) word. -/
def SysPrefix (k : BitVec 13) : Prop := k = 6817#13 ∨ k = 6821#13 ∨ k = 6825#13

private theorem crn_of (k : BitVec 13) (op1 : BitVec 3) (crn crm : BitVec 4) (op2 : BitVec 3) (rt : BitVec 5) :
    (k +++ op1 +++ crn +++ crm +++ op2 +++ rt).extractLsb' 12 4 = crn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem bit19 (op1 : BitVec 3) (crn crm : BitVec 4) (op2 : BitVec 3) (rt : BitVec 5) (k : BitVec 13)
    (hk : SysPrefix k) : (k +++ op1 +++ crn +++ crm +++ op2 +++ rt).extractLsb' 19 1 = 1#1 := by
  rcases hk with rfl | rfl | rfl <;>
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega

private theorem top10 (op1 : BitVec 3) (crn crm : BitVec 4) (op2 : BitVec 3) (rt : BitVec 5) (k : BitVec 13)
    (hk : SysPrefix k) :
    ((k +++ op1 +++ crn +++ crm +++ op2 +++ rt) &&& 0xFFC00000#32 == 0xD5000000#32 ||
      (k +++ op1 +++ crn +++ crm +++ op2 +++ rt) &&& 0xFFC00000#32 == 0xD5400000#32) = true := by
  have h : (k +++ op1 +++ crn +++ crm +++ op2 +++ rt) &&& 0xFFC00000#32 = 0xD5000000#32 ∨
      (k +++ op1 +++ crn +++ crm +++ op2 +++ rt) &&& 0xFFC00000#32 = 0xD5400000#32 := by
    rcases hk with rfl | rfl | rfl
    · left
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_append]
      iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
      omega
    · left
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_append]
      iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
      omega
    · right
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_append]
      iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
      omega
  rcases h with h | h <;> simp [h]

/-- **`ImpDefSysWord` on a system word is the `CRn` test.** -/
theorem impDefSysWord_sys (k : BitVec 13) (hk : SysPrefix k) (op1 : BitVec 3) (crn crm : BitVec 4) (op2 : BitVec 3)
    (rt : BitVec 5) : ImpDefSysWord (k +++ op1 +++ crn +++ crm +++ op2 +++ rt) = (crn == 11#4 || crn == 15#4) := by
  unfold ImpDefSysWord
  rw [top10 op1 crn crm op2 rt k hk, bit19 op1 crn crm op2 rt k hk, crn_of]
  rfl

/-- **A DC GVA / GZVA SYS word is a `SysTagZeroWord`.** -/
theorem sysTagZeroWord_sys (op1 : BitVec 3) (crn crm : BitVec 4) (op2 : BitVec 3) (rt : BitVec 5)
    (h : (op1 == 3#3 && crn == 7#4 && crm == 4#4 && (op2 == 3#3 || op2 == 4#3)) = true) :
    SysTagZeroWord (6817#13 +++ op1 +++ crn +++ crm +++ op2 +++ rt) = true := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h2 | h2⟩ := h <;> subst h2 <;> unfold SysTagZeroWord
  · have e : (6817#13 +++ 3#3 +++ 7#4 +++ 4#4 +++ 3#3 +++ rt) &&& 0xFFFFFFE0#32 = 0xD50B7460#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_append]
      iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
      omega
    rw [e]; rfl
  · have e : (6817#13 +++ 3#3 +++ 7#4 +++ 4#4 +++ 4#3 +++ rt) &&& 0xFFFFFFE0#32 = 0xD50B7480#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_append]
      iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
      omega
    rw [e]; rfl

/-- **An LDXP / LDAXP word with `sz = 1` and `Rt = Rt2` is an `LdxpOverlap128Word`.** -/
theorem ldxpOverlap128Word_pair (k : BitVec 15) (hk : k = 4350#15 ∨ k = 4351#15) (Rn Rt : BitVec 5) :
    LdxpOverlap128Word (1#1 +++ 1#1 +++ k +++ Rt +++ Rn +++ Rt) = true := by
  unfold LdxpOverlap128Word
  have e0 : (1#1 +++ 1#1 +++ k +++ Rt +++ Rn +++ Rt).extractLsb' 0 5 = Rt := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have e10 : (1#1 +++ 1#1 +++ k +++ Rt +++ Rn +++ Rt).extractLsb' 10 5 = Rt := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have em : (1#1 +++ 1#1 +++ k +++ Rt +++ Rn +++ Rt) &&& 0xFFFF0000#32 = 0xC87F0000#32 := by
    rcases hk with rfl | rfl <;>
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_append]
      iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
      omega
  rw [e0, e10, em]; simp

end

end IsaWitness.Std.Cycle.Proof
