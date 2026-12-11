module
public import IsaWitness.Std.Cycle.Proof.S3SeeRaisesFp
public import IsaWitness.Std.Cycle.Proof.S3RaisesMore
import all IsaWitness.Std.Cycle.Proof.S3RaisesMore
import all IsaWitness.Std.Cycle.Proof.S3SeeRaisesMore
public import IsaWitness.Std.Forms.ScalarFP.SimdFromFixed
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpConvertRaises
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpToIntRaises
public meta import Lean

open Lean Elab Tactic Meta
open IsaWitness.Std.SimdControlFacts IsaWitness.Std.Cycle.Proof.S3SeeRaisesSimd
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle.Proof.S3SeeRaisesMore IsaWitness.Std.Cycle.Proof.S3SeeRaisesFp IsaWitness.Std.Cycle.Proof.S3RaisesMore
namespace IsaWitness.Std.Cycle.Proof.S3SeeRaisesKern
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-!
# FP conversion kernels raise only SEE-free kinds (decision 144, cleanup 2.3)

The SIMD fixed-point conversions (Scvtf/Ucvtf, Fcvtzs/Fcvtzu, scaled and unscaled) run one FP kernel per lane in a
`RangeTransfer` loop. The census tactic re-walks the kernel's effect tree in every lane and every branch. Here the
loop is one induction, and each lane is the DecodeEL0 safety lemma for its kernel (`intToFloatAt_safe`,
`floatToInteger_safe`), lowered by `rk_lower`. `kern_rk_cases` applies these lemmas by head before the generic step.
-/

/-- The generic census step (as in `S3SeeRaisesFp`). -/
local macro "rk_gen" : tactic =>
  `(tactic| repeat' (first | assumption | srk_kont | srk_kind | srf_step_g | ssimd_rk_step | (intro _) | split | contradiction | srk_delta))

public section

/-- A `RangeTransfer` loop of allowed steps onto an allowed tail raises only allowed kinds. -/
theorem rk_programFrom {α : Type} (start n : Nat) (step : Nat → α → (α → Prog) → Prog) (accum : α)
    (next : α → Prog) (hs : ∀ i a k, (∀ v, (k v).Raises seeFreeKinds) → (step i a k).Raises seeFreeKinds)
    (hn : ∀ v, (next v).Raises seeFreeKinds) :
    (RangeTransfer.programFrom start n step accum next).Raises seeFreeKinds := by
  induction n generalizing start accum with
  | zero => exact hn accum
  | succ n ih => exact hs _ _ _ (fun v => ih _ _)

/-- SEE-free raises are allowed raises. -/
theorem raises_allowed_of_seeFree {p : Prog} (h : p.Raises seeFreeKinds) : p.Raises allowedKinds :=
  S3SeeRaisesSimd.raises_mono (by
    intro k hk; rw [seeFreeKinds_eq] at hk; rw [allowedKinds_eq]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
    rcases hk with rfl | rfl | rfl <;> simp) h

/-- Writing the whole vector register. -/
theorem rk_writeV128 (dst : Fin 32) (final : BitVec 128) :
    (SimdReg.writeV dst (fun _ => final)).Raises seeFreeKinds := by
  unfold SimdReg.writeV
  rk_gen

section
variable {real : Type} [SailReal real] [SailReal.Laws real]

theorem rk_fromFixedLane (fmt : Forms.ScalarFP.Format) {w : Nat} (g : Forms.ScalarFP.SimdToFixed.Geometry fmt w) (fraction : Forms.ScalarFP.SimdFromFixed.Fraction fmt)
    (unsigned : Bool) (fpcr : BitVec 64) (input : BitVec w) (dst : Fin 32) (initial : BitVec 128) :
    (Forms.ScalarFP.SimdFromFixed.laneProgram (real := real) fmt g fraction unsigned fpcr input dst initial).Raises seeFreeKinds := by
  unfold Forms.ScalarFP.SimdFromFixed.laneProgram RangeTransfer.program
  apply rk_programFrom
  · intro i a k hk
    unfold Forms.ScalarFP.SimdFromFixed.stepProg Forms.ScalarFP.SimdFromFixed.compute
    exact rk_lower _ _ (effRF_of_safe _ (Decode.ScalarFpSafety.intToFloatAt_safe _ _ _ _ _ _)) (fun _ => hk _)
  · intro final; exact rk_writeV128 dst final

theorem rk_fromFixedProgramAt (site : Nat) (fmt : Forms.ScalarFP.Format) {w : Nat} (g : Forms.ScalarFP.SimdToFixed.Geometry fmt w)
    (fraction : Forms.ScalarFP.SimdFromFixed.Fraction fmt) (unsigned : Bool) (d n : Fin 32) :
    (Forms.ScalarFP.SimdFromFixed.programAt (real := real) site fmt g fraction unsigned d n).Raises seeFreeKinds := by
  unfold Forms.ScalarFP.SimdFromFixed.programAt Forms.ScalarFP.SimdFromFixed.mergeProg Forms.ScalarFP.SimdFromFixed.resultProg
  repeat' (first | exact rk_fromFixedLane _ _ _ _ _ _ _ _ | assumption | srk_kont | srk_kind | srf_step_g | ssimd_rk_step | (intro _) | split | contradiction | srk_delta)

theorem rk_fromFixedProgram (fmt : Forms.ScalarFP.Format) {w : Nat} (g : Forms.ScalarFP.SimdToFixed.Geometry fmt w) (fraction : Forms.ScalarFP.SimdFromFixed.Fraction fmt)
    (unsigned : Bool) (d n : Fin 32) :
    (Forms.ScalarFP.SimdFromFixed.program (real := real) fmt g fraction unsigned d n).Raises seeFreeKinds :=
  rk_fromFixedProgramAt _ _ _ _ _ _ _

theorem rk_fromFixedUnscaled (fmt : Forms.ScalarFP.Format) {w : Nat} (g : Forms.ScalarFP.SimdToFixed.Geometry fmt w) (unsigned : Bool) (d n : Fin 32) :
    (Forms.ScalarFP.SimdFromFixed.unscaledProgram (real := real) fmt g unsigned d n).Raises seeFreeKinds := by
  unfold Forms.ScalarFP.SimdFromFixed.unscaledProgram Forms.ScalarFP.SimdFromFixed.unscaledMergeProg Forms.ScalarFP.SimdFromFixed.unscaledResultProg
  repeat' (first | exact rk_fromFixedLane _ _ _ _ _ _ _ _ | assumption | srk_kont | srk_kind | srf_step_g | ssimd_rk_step | (intro _) | split | contradiction | srk_delta)

theorem rk_toFixedLane (fmt : Forms.ScalarFP.Format) {w : Nat} (g : Forms.ScalarFP.SimdToFixed.Geometry fmt w) (fraction : Nat) (mode : Forms.ScalarFP.ToFixed.Rounding)
    (unsigned : Bool) (fpcr : BitVec 64) (input : BitVec w) (dst : Fin 32) (initial : BitVec 128) :
    (Forms.ScalarFP.SimdToFixed.laneProgram (real := real) fmt g fraction mode unsigned fpcr input dst initial).Raises seeFreeKinds := by
  unfold Forms.ScalarFP.SimdToFixed.laneProgram RangeTransfer.program
  apply rk_programFrom
  · intro i a k hk
    unfold Forms.ScalarFP.SimdToFixed.stepProg
    exact rk_lower _ _ (effRF_of_safe _ (Decode.ScalarFpSafety.floatToInteger_safe _ _ _ _ _ _ _)) (fun _ => hk _)
  · intro final; exact rk_writeV128 dst final

theorem rk_toFixedProgramAt (site : Nat) (fmt : Forms.ScalarFP.Format) {w : Nat} (g : Forms.ScalarFP.SimdToFixed.Geometry fmt w) (fraction : Nat)
    (mode : Forms.ScalarFP.ToFixed.Rounding) (unsigned : Bool) (d n : Fin 32) :
    (Forms.ScalarFP.SimdToFixed.programAt (real := real) site fmt g fraction mode unsigned d n).Raises seeFreeKinds := by
  unfold Forms.ScalarFP.SimdToFixed.programAt Forms.ScalarFP.SimdToFixed.mergeProg Forms.ScalarFP.SimdToFixed.resultProg
  repeat' (first | exact rk_toFixedLane _ _ _ _ _ _ _ _ _ | assumption | srk_kont | srk_kind | srf_step_g | ssimd_rk_step | (intro _) | split | contradiction | srk_delta)

theorem rk_toFixedProgram (fmt : Forms.ScalarFP.Format) {w : Nat} (g : Forms.ScalarFP.SimdToFixed.Geometry fmt w) (mode : Forms.ScalarFP.ToFixed.Rounding) (unsigned : Bool)
    (d n : Fin 32) : (Forms.ScalarFP.SimdToFixed.program (real := real) fmt g mode unsigned d n).Raises seeFreeKinds :=
  rk_toFixedProgramAt _ _ _ _ _ _ _ _

theorem rk_toFixedBulk (fmt : Forms.ScalarFP.Format) {w : Nat} (g : Forms.ScalarFP.SimdToFixed.Geometry fmt w) (mode : Forms.ScalarFP.ToFixed.Rounding) (unsigned : Bool)
    (d n : Fin 32) : (Forms.ScalarFP.SimdToFixed.bulkProgram (real := real) fmt g mode unsigned d n).Raises seeFreeKinds :=
  rk_toFixedProgramAt _ _ _ _ _ _ _ _

theorem rk_toFixedScaled (fmt : Forms.ScalarFP.Format) {w : Nat} (g : Forms.ScalarFP.SimdToFixed.Geometry fmt w) (fraction : Forms.ScalarFP.SimdToFixed.Fraction fmt)
    (unsigned : Bool) (d n : Fin 32) :
    (Forms.ScalarFP.SimdToFixed.scaledProgram (real := real) fmt g fraction unsigned d n).Raises seeFreeKinds :=
  rk_toFixedProgramAt _ _ _ _ _ _ _ _

end
end

private meta def kernRule : Name → Option Name
  | ``Forms.ScalarFP.SimdFromFixed.laneProgram => some ``rk_fromFixedLane
  | ``Forms.ScalarFP.SimdFromFixed.programAt => some ``rk_fromFixedProgramAt
  | ``Forms.ScalarFP.SimdFromFixed.program => some ``rk_fromFixedProgram
  | ``Forms.ScalarFP.SimdFromFixed.unscaledProgram => some ``rk_fromFixedUnscaled
  | ``Forms.ScalarFP.SimdToFixed.laneProgram => some ``rk_toFixedLane
  | ``Forms.ScalarFP.SimdToFixed.programAt => some ``rk_toFixedProgramAt
  | ``Forms.ScalarFP.SimdToFixed.program => some ``rk_toFixedProgram
  | ``Forms.ScalarFP.SimdToFixed.bulkProgram => some ``rk_toFixedBulk
  | ``Forms.ScalarFP.SimdToFixed.scaledProgram => some ``rk_toFixedScaled
  | _ => none

/-- Close a raise-kind goal whose program head is an FP conversion kernel program. -/
elab "kern_wrap" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← whnfR (← instantiateMVars (← g.getType))
  unless t.getAppFn.isConstOf ``Prog.Raises do throwError "kern_wrap: not a raise-kind goal"
  let p := t.getAppArgs.back!.consumeMData.headBeta
  let some h := p.getAppFn.constName? | throwError "kern_wrap: no constant head"
  let some rule := kernRule h | throwError "kern_wrap: no rule for {h}"
  let g' ← g.replaceTargetDefEq (mkAppN t.getAppFn (t.getAppArgs.pop.push p))
  replaceMainGoal (← g'.apply (← mkConstWithFreshMVarLevels rule))

/-- The census loop with the kernel and FP-wrapper summaries tried first. -/
macro "kern_rk_cases" : tactic =>
  `(tactic| (
    intro c hc
    intros
    cases_head hc
    repeat' (rcases hc with _ | ⟨_, hc⟩)
    all_goals repeat' (first | assumption | kern_wrap | fp_wrap | srk_kont | srk_kind | srf_step_g | ssimd_rk_step | (intro _) | split | contradiction | srk_delta)))

/-- The SEE-free closer with the kernel and FP-wrapper summaries tried first. -/
macro "kern_close" : tactic =>
  `(tactic| (repeat' (first | assumption | kern_wrap | fp_wrap | srk_kont | srk_kind | srf_step_g | ssimd_rk_step | (intro _) | split | contradiction | srk_delta)))

/-- An `allowedKinds` goal on a kernel program: lift the SEE-free kernel summary. -/
macro "kernA_wrap" : tactic => `(tactic| (apply raises_allowed_of_seeFree; kern_wrap))

/-- The `allowedKinds` census loop (`simd_rk_cases`) with the kernel summaries tried first. -/
macro "kernA_rk_cases" : tactic =>
  `(tactic| (
    intro c hc
    intros
    cases_head hc
    repeat' (rcases hc with _ | ⟨_, hc⟩)
    all_goals repeat' (first | assumption | kernA_wrap | rk_kont | rk_kind | rf_step | simd_rk_step | (intro _) | split | contradiction | rk_delta)))

end IsaWitness.Std.Cycle.Proof.S3SeeRaisesKern
