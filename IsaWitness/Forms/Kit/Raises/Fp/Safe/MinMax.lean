module
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.Safe
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.Unpack
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.NaN
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.Round
public import IsaWitness.Forms.Kit.Raises.Data
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.Convert
import IsaWitness.Forms.Kit.Raises.Fp.Safe.Safe
import IsaWitness.Forms.Kit.Raises.Fp.Safe.Convert
import IsaWitness.Forms.Kit.Raises.Fp.Safe.Unpack
/-! Port of v10 `Cycle.Proof.S3MinMaxSafe` into the raises kit (D694). -/

/-!
# `SafeRaises` for the FP minimum/maximum, round-to-odd narrowing and JavaScript-convert kernels

`MinMax.value` (FMAX/FMIN/FMAXNM/FMINNM), `Precision.convertWithMode` at any rounding mode (FCVTXN,
scalar and
vector, use `.odd`), and `JavaScriptToInt.computation` (FJCVTZS).

Every `Effects.raise` in `MinMax.value` is `Error_Undefined`. Proved piecewise: `finish`,
`afterUnpack`, `base`,
then `value`, so no single goal unfolds the whole kernel.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Forms.Impl.Forms.ScalarFP
open IsaWitness.Forms.Impl

namespace IsaWitness.Forms.Kit.Raises.Fp.Safety
set_option autoImplicit false

public section

variable {real : Type} [SailReal real] [SailReal.Laws real]

theorem bumpAll_safe {α : Type} (sites : List Nat) (tail : Effects α) (safe : SafeRaises tail) :
    SafeRaises (MinMax.bumpAll sites tail) := by
  unfold MinMax.bumpAll
  induction sites with
  | nil => exact safe
  | cons k ks ih => exact ih

theorem signal_safe (e : FPExc) (fpcr : BitVec 64) : SafeRaises (Effects.signal e fpcr) := by
  unfold Effects.signal
  repeat (first | exact trivial | (simp only [SafeRaises]) | split | intro _)

set_option maxHeartbeats 4000000 in
theorem finish_safe (fmt : Format) (minimum alternate : Bool) (a b : MinMax.Checked real)
    (fpcr : BitVec 64) (hn : ¬ IsNaN a.val.1 ∧ ¬ IsNaN b.val.1) :
    SafeRaises (MinMax.finish fmt minimum alternate a b fpcr hn) := by
  unfold MinMax.finish
  apply bumpAll_safe
  dsimp only
  iterate 60 (try first
    | exact trivial
    | exact denorms_safe _ _ _ _
    | exact round_safe _ _ _ _ _ _
    | (apply safeRaises_bind)
    | (intro x; rcases x with ⟨_, _⟩)
    | (intro _)
    | split
    | (dsimp only))

set_option maxHeartbeats 4000000 in
theorem minMaxAfterUnpack_safe (fmt : Format) (minimum alternate : Bool) (a b : MinMax.Checked real)
    (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) :
    SafeRaises (MinMax.afterUnpack fmt minimum alternate a b op1 op2 fpcr) := by
  unfold MinMax.afterUnpack
  split
  · exact trivial
  · split
    · exact safeRaises_bind _ _ (signal_safe _ _) (fun _ => trivial)
    · refine safeRaises_bind _ _ (safeRaises_refine _ _ (processNaNs_safe _ _ _ _ _ _ _)) (fun nan
        => ?_)
      split
      · exact finish_safe _ _ _ _ _ _ _
      · exact trivial

set_option maxHeartbeats 4000000 in
theorem base_safe (fmt : Format) (minimum alternate : Bool) (op1 op2 : BitVec fmt.bits)
    (fpcr : BitVec 64) : SafeRaises (MinMax.base (real :=
        real) fmt minimum alternate op1 op2 fpcr) := by
  unfold MinMax.base
  apply bumpAll_safe
  refine safeRaises_bind _ _ (safeRaises_refine _ _ (unpack_safe _ _ _)) (fun a => ?_)
  refine safeRaises_bind _ _ (safeRaises_refine _ _ (unpack_safe _ _ _)) (fun b => ?_)
  exact minMaxAfterUnpack_safe _ _ _ _ _ _ _ _

theorem alternateControl_safe (fpcr : BitVec 64) : SafeRaises (MinMax.alternateControl fpcr) := by
  unfold MinMax.alternateControl
  exact safeRaises_bind _ _ (fun _ => trivial) (fun _ => trivial)

set_option maxHeartbeats 4000000 in
/-- **`MinMax.value` raises only `Error_Undefined`** (FMAX, FMIN, FMAXNM, FMINNM; scalar and
vector). -/
theorem minMax_value_safe (fmt : Format) (minimum numeric : Bool) (op1 op2 : BitVec fmt.bits)
    (fpcr : BitVec 64) : SafeRaises (MinMax.value (real :=
        real) fmt minimum numeric op1 op2 fpcr) := by
  unfold MinMax.value
  split
  · apply bumpAll_safe
    refine safeRaises_bind _ _ (unpack_safe _ _ _) (fun a => ?_)
    refine safeRaises_bind _ _ (unpack_safe _ _ _) (fun b => ?_)
    refine safeRaises_bind _ _ (alternateControl_safe _) (fun alt => ?_)
    exact safeRaises_bind _ _ trivial (fun _ => base_safe _ _ _ _ _ _)
  · exact safeRaises_bind _ _ (alternateControl_safe _) (fun _ => base_safe _ _ _ _ _ _)


/-- **`Precision.convertWithMode` raises only `Error_Undefined`**, at every mode (FCVTXN uses
`.odd`). -/
theorem precisionConvertWithMode_safe (src dst : Format) (op : BitVec src.bits) (ctrl : BitVec 64)
    (mode : Precision.Mode) :
    SafeRaises (Precision.convertWithMode (real := real) src dst op ctrl mode) := by
  unfold Precision.convertWithMode Precision.convertBody
  repeat' first | exact unpackCV_safe _ _ _ | exact afterUnpack_safe _ _ _ _ _ _ | rk_fp_step

omit [SailReal.Laws real] in
set_option maxHeartbeats 4000000 in
theorem jsComplete_safe (op fpcr : BitVec 64) (u : JavaScriptToInt.Unpacked (real := real)) :
    SafeRaises (JavaScriptToInt.complete (real := real) op fpcr u) := by
  unfold JavaScriptToInt.complete
  obtain ⟨ty, sgn, value⟩ := u
  dsimp only
  repeat' first | exact trivial | split | rk_fp_step

omit [SailReal.Laws real] in
set_option maxHeartbeats 4000000 in
/-- **`JavaScriptToInt.computation` raises only `Error_Undefined`** (FJCVTZS). -/
theorem javaScriptToInt_computation_safe (op fpcr : BitVec 64) :
    SafeRaises (JavaScriptToInt.computation (real := real) op fpcr) := by
  unfold JavaScriptToInt.computation
  refine safeRaises_bind _ _ (fun _ => trivial) (fun alt => ?_)
  exact safeRaises_bind _ _ (unpackWithExceptions_safe _ _ _ _) (fun u => jsComplete_safe _ _ _)

end

end IsaWitness.Forms.Kit.Raises.Fp.Safety

#print axioms IsaWitness.Forms.Kit.Raises.Fp.Safety.minMax_value_safe
#print axioms IsaWitness.Forms.Kit.Raises.Fp.Safety.precisionConvertWithMode_safe
#print axioms IsaWitness.Forms.Kit.Raises.Fp.Safety.javaScriptToInt_computation_safe
