module
public import IsaWitness.Std.Cycle.Proof.S3GapReadArgs
import all IsaWitness.Std.Kit.Translate.Internal.Spec

/-! # The VA bit-55 straddle reaches the TTBR1 half (plan item 3.6)

An access whose bytes do not all share VA bit 55 (`¬ NoVaRangeStraddle`) has a byte with bit 55 set, i.e. in the
TTBR1 half. Under `E0PD1` that byte's walk configuration has `e0pd`, and `translate` then faults at level 0 with no
update and no walk. These are the model-side facts the straddle closer is built from. -/

open IsaWitness.Std IsaWitness.Std.Translate

namespace IsaWitness.Std.Cycle.Proof.S3StraddleFault
set_option autoImplicit false

public section

/-- A straddling access has a byte in the TTBR1 half. -/
theorem straddle_hasHigh {va : BitVec 64} {n : Nat} (h : ¬ NoVaRangeStraddle va n) :
    ∃ i < n, (va + BitVec.ofNat 64 i).getLsbD 55 = true := by
  unfold NoVaRangeStraddle at h
  obtain ⟨i, hi⟩ := Classical.not_forall.1 h
  obtain ⟨hi, hne⟩ := Classical.not_imp.1 hi
  by_cases hv : va.getLsbD 55 = true
  · refine ⟨0, by omega, ?_⟩
    simpa using hv
  · refine ⟨i, hi, ?_⟩
    cases hb : (va + BitVec.ofNat 64 i).getLsbD 55
    · exact absurd (hb.trans (by simpa using hv : va.getLsbD 55 = false).symm) hne
    · rfl

/-- `translate` under `e0pd`: one alternative, a level-0 translation fault with no update; no walk reads. -/
theorem translate_e0pd {c : Translate.Cfg} (h : c.e0pd = true) (m : Translate.PhysMem) (acc : Translate.Access)
    (va : BitVec 64) :
    Translate.translate c m acc va =
      { reads := [], leaf := none, alts := [{ outcome := .fault .translation 0, update := none }], residuals := [] } := by
  unfold Translate.translate
  simp [h]

end

end IsaWitness.Std.Cycle.Proof.S3StraddleFault
