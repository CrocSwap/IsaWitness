/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.IntegralExit
public import IsaWitness.Std.Cycle.Proof.FpOnlyLanes
public import IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegralForms
public import IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegralNForms
import all IsaWitness.Std.Model.SimdAccess.Defs
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Kit.RealBtiStep.Defs
import all IsaWitness.Std.Model.BtiStep

/-! # SimdIntegralExit: SIMD FP round-to-integral forms keep the relaxed FP form exit

Vector `FRINT{A,I,M,N,P,X,Z}` (half and single/double) and `FRINT{32,64}{X,Z}`: the lane loop is `FpStop`
(FpOnlyLanes), the access guards lift it (AccessOrdering), and every decoded case is `AccessExit`. -/

open Sail ArmFull IsaWitness.Std.Forms.ScalarFP
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

theorem AccessExit.simdIntegralProgram {W : Footprint} {x : State} (R : Type) [SailReal R] [SailReal.Laws R]
    {fmt : Format} {w : Nat} (g : SimdRoundIntegral.Layout fmt w) (precise : Bool) (mode : ToFixed.Rounding)
    (d n : Fin 32) : AccessExit W x (SimdRoundIntegral.program (real := R) g precise mode d n) := by
  unfold SimdRoundIntegral.program
  apply AccessExit.checkAdvSimd
  apply AccessExit.of_fpStop
  refine FpStop.peek fun op => FpStop.choose (d := Undef.bits w) trivial fun seed => FpStop.control.bump ?_
  unfold SimdRoundIntegral.loopProgram
  refine FpStop.rangeTransfer _ _ _ _ (fun i a k hk => ?_) fun _ => FpStop.writeV _ _
  unfold SimdRoundIntegral.laneProgram
  exact FpStop.fpLane _ _ (fun c => FpOnly.integral (real := R) fmt mode precise _ c) fun _ => hk _

theorem AccessExit.simdIntegralNProgram {W : Footprint} {x : State} (R : Type) [SailReal R] [SailReal.Laws R]
    {width : RoundIntegralN.Width} {w : Nat} (g : SimdRoundIntegralN.Layout width w) (size : RoundIntegralN.Width)
    (mode : ToFixed.Rounding) (d n : Fin 32) :
    AccessExit W x (SimdRoundIntegralN.program (real := R) g size mode d n) := by
  unfold SimdRoundIntegralN.program
  apply AccessExit.checkAdvSimd
  apply AccessExit.of_fpStop
  refine FpStop.peek fun op => FpStop.choose (d := Undef.bits w) trivial fun seed => FpStop.control.bump ?_
  unfold SimdRoundIntegralN.loopProgram
  refine FpStop.rangeTransfer _ _ _ _ (fun i a k hk => ?_) fun _ => FpStop.writeV _ _
  unfold SimdRoundIntegralN.laneProgram
  exact FpStop.fpLane _ _ (fun c => FpOnly.integralN (real := R) width size mode _ c) fun _ => hk _

theorem AccessExit.simdIntegral {W : Footprint} {x : State} (R : Type) [SailReal R] [SailReal.Laws R]
    (site : Nat) (bti current half : Bool) (fixed : ToFixed.Rounding) (precise : Bool) (sz q : BitVec 1)
    (d n : Fin 32) :
    AccessExit W x (SimdRoundIntegral.vectorProg R site bti current half fixed precise sz q d n) := by
  have no : AccessExit W x (SimdRoundIntegral.reject bti) := AccessExit.eodW bti AccessExit.undefined
  have acc : ∀ {fmt : Format} {w : Nat} (g : SimdRoundIntegral.Layout fmt w),
      AccessExit W x (SimdRoundIntegral.accept R site bti current fixed precise g d n) := by
    intro fmt w g
    unfold SimdRoundIntegral.accept
    apply AccessExit.closed.bump
    split
    · exact AccessExit.peek fun _ => AccessExit.eodW bti (AccessExit.simdIntegralProgram R _ _ _ _ _)
    · exact AccessExit.eodW bti (AccessExit.simdIntegralProgram R _ _ _ _ _)
  unfold SimdRoundIntegral.vectorProg
  split
  · exact AccessExit.closed.test (acc _) no
  · split
    · exact acc _
    · split
      · exact acc _
      · exact no

theorem AccessExit.simdIntegralN {W : Footprint} {x : State} (R : Type) [SailReal R] [SailReal.Laws R]
    (bti current : Bool) (size : RoundIntegralN.Width) (sz q : BitVec 1) (d n : Fin 32) :
    AccessExit W x (SimdRoundIntegralN.vectorProg R bti current size sz q d n) := by
  have no : AccessExit W x (SimdRoundIntegralN.reject bti) := AccessExit.eodW bti AccessExit.undefined
  have acc : ∀ {width : RoundIntegralN.Width} {w : Nat} (g : SimdRoundIntegralN.Layout width w),
      AccessExit W x (SimdRoundIntegralN.accept R bti current size g d n) := by
    intro width w g
    unfold SimdRoundIntegralN.accept
    split
    · exact AccessExit.peek fun _ => AccessExit.eodW bti (AccessExit.simdIntegralNProgram R _ _ _ _ _)
    · exact AccessExit.eodW bti (AccessExit.simdIntegralNProgram R _ _ _ _ _)
  unfold SimdRoundIntegralN.vectorProg
  refine AccessExit.closed.test ?_ no
  split
  · exact acc _
  · split
    · exact acc _
    · exact no

private theorem accessSFrintAHalf : AccessForm SimdRoundIntegral.FrintAHalf.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := SimdRoundIntegral.FrintAHalf.body) hd hs _ cs hc
  intro b
  unfold SimdRoundIntegral.FrintAHalf.body
  erw [Case.ofLawful_prog]
  unfold SimdRoundIntegral.FrintAHalf.tail
  exact AccessExit.simdIntegral R _ _ _ _ _ _ _ _ _ _

private theorem accessSFrintAVector : AccessForm SimdRoundIntegral.FrintAVector.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := SimdRoundIntegral.FrintAVector.body) hd hs _ cs hc
  intro b
  unfold SimdRoundIntegral.FrintAVector.body
  erw [Case.ofLawful_prog]
  unfold SimdRoundIntegral.FrintAVector.tail
  exact AccessExit.simdIntegral R _ _ _ _ _ _ _ _ _ _

private theorem accessSFrintIHalf : AccessForm SimdRoundIntegral.FrintIHalf.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := SimdRoundIntegral.FrintIHalf.body) hd hs _ cs hc
  intro b
  unfold SimdRoundIntegral.FrintIHalf.body
  erw [Case.ofLawful_prog]
  unfold SimdRoundIntegral.FrintIHalf.tail
  exact AccessExit.simdIntegral R _ _ _ _ _ _ _ _ _ _

private theorem accessSFrintIVector : AccessForm SimdRoundIntegral.FrintIVector.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := SimdRoundIntegral.FrintIVector.body) hd hs _ cs hc
  intro b
  unfold SimdRoundIntegral.FrintIVector.body
  erw [Case.ofLawful_prog]
  unfold SimdRoundIntegral.FrintIVector.tail
  exact AccessExit.simdIntegral R _ _ _ _ _ _ _ _ _ _

private theorem accessSFrintMHalf : AccessForm SimdRoundIntegral.FrintMHalf.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := SimdRoundIntegral.FrintMHalf.body) hd hs _ cs hc
  intro b
  unfold SimdRoundIntegral.FrintMHalf.body
  erw [Case.ofLawful_prog]
  unfold SimdRoundIntegral.FrintMHalf.tail
  exact AccessExit.simdIntegral R _ _ _ _ _ _ _ _ _ _

private theorem accessSFrintMVector : AccessForm SimdRoundIntegral.FrintMVector.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := SimdRoundIntegral.FrintMVector.body) hd hs _ cs hc
  intro b
  unfold SimdRoundIntegral.FrintMVector.body
  erw [Case.ofLawful_prog]
  unfold SimdRoundIntegral.FrintMVector.tail
  exact AccessExit.simdIntegral R _ _ _ _ _ _ _ _ _ _

private theorem accessSFrintNHalf : AccessForm SimdRoundIntegral.FrintNHalf.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := SimdRoundIntegral.FrintNHalf.body) hd hs _ cs hc
  intro b
  unfold SimdRoundIntegral.FrintNHalf.body
  erw [Case.ofLawful_prog]
  unfold SimdRoundIntegral.FrintNHalf.tail
  exact AccessExit.simdIntegral R _ _ _ _ _ _ _ _ _ _

private theorem accessSFrintNVector : AccessForm SimdRoundIntegral.FrintNVector.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := SimdRoundIntegral.FrintNVector.body) hd hs _ cs hc
  intro b
  unfold SimdRoundIntegral.FrintNVector.body
  erw [Case.ofLawful_prog]
  unfold SimdRoundIntegral.FrintNVector.tail
  exact AccessExit.simdIntegral R _ _ _ _ _ _ _ _ _ _

private theorem accessSFrintPHalf : AccessForm SimdRoundIntegral.FrintPHalf.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := SimdRoundIntegral.FrintPHalf.body) hd hs _ cs hc
  intro b
  unfold SimdRoundIntegral.FrintPHalf.body
  erw [Case.ofLawful_prog]
  unfold SimdRoundIntegral.FrintPHalf.tail
  exact AccessExit.simdIntegral R _ _ _ _ _ _ _ _ _ _

private theorem accessSFrintPVector : AccessForm SimdRoundIntegral.FrintPVector.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := SimdRoundIntegral.FrintPVector.body) hd hs _ cs hc
  intro b
  unfold SimdRoundIntegral.FrintPVector.body
  erw [Case.ofLawful_prog]
  unfold SimdRoundIntegral.FrintPVector.tail
  exact AccessExit.simdIntegral R _ _ _ _ _ _ _ _ _ _

private theorem accessSFrintXHalf : AccessForm SimdRoundIntegral.FrintXHalf.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := SimdRoundIntegral.FrintXHalf.body) hd hs _ cs hc
  intro b
  unfold SimdRoundIntegral.FrintXHalf.body
  erw [Case.ofLawful_prog]
  unfold SimdRoundIntegral.FrintXHalf.tail
  exact AccessExit.simdIntegral R _ _ _ _ _ _ _ _ _ _

private theorem accessSFrintXVector : AccessForm SimdRoundIntegral.FrintXVector.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := SimdRoundIntegral.FrintXVector.body) hd hs _ cs hc
  intro b
  unfold SimdRoundIntegral.FrintXVector.body
  erw [Case.ofLawful_prog]
  unfold SimdRoundIntegral.FrintXVector.tail
  exact AccessExit.simdIntegral R _ _ _ _ _ _ _ _ _ _

private theorem accessSFrintZHalf : AccessForm SimdRoundIntegral.FrintZHalf.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := SimdRoundIntegral.FrintZHalf.body) hd hs _ cs hc
  intro b
  unfold SimdRoundIntegral.FrintZHalf.body
  erw [Case.ofLawful_prog]
  unfold SimdRoundIntegral.FrintZHalf.tail
  exact AccessExit.simdIntegral R _ _ _ _ _ _ _ _ _ _

private theorem accessSFrintZVector : AccessForm SimdRoundIntegral.FrintZVector.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := SimdRoundIntegral.FrintZVector.body) hd hs _ cs hc
  intro b
  unfold SimdRoundIntegral.FrintZVector.body
  erw [Case.ofLawful_prog]
  unfold SimdRoundIntegral.FrintZVector.tail
  exact AccessExit.simdIntegral R _ _ _ _ _ _ _ _ _ _

private theorem accessSFrint32x : AccessForm SimdRoundIntegralN.Frint32x.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := SimdRoundIntegralN.Frint32x.body) hd hs _ cs hc
  intro b
  unfold SimdRoundIntegralN.Frint32x.body
  erw [Case.ofLawful_prog]
  unfold SimdRoundIntegralN.Frint32x.tail
  exact AccessExit.simdIntegralN R _ _ _ _ _ _ _

private theorem accessSFrint32z : AccessForm SimdRoundIntegralN.Frint32z.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := SimdRoundIntegralN.Frint32z.body) hd hs _ cs hc
  intro b
  unfold SimdRoundIntegralN.Frint32z.body
  erw [Case.ofLawful_prog]
  unfold SimdRoundIntegralN.Frint32z.tail
  exact AccessExit.simdIntegralN R _ _ _ _ _ _ _

private theorem accessSFrint64x : AccessForm SimdRoundIntegralN.Frint64x.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := SimdRoundIntegralN.Frint64x.body) hd hs _ cs hc
  intro b
  unfold SimdRoundIntegralN.Frint64x.body
  erw [Case.ofLawful_prog]
  unfold SimdRoundIntegralN.Frint64x.tail
  exact AccessExit.simdIntegralN R _ _ _ _ _ _ _

private theorem accessSFrint64z : AccessForm SimdRoundIntegralN.Frint64z.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := SimdRoundIntegralN.Frint64z.body) hd hs _ cs hc
  intro b
  unfold SimdRoundIntegralN.Frint64z.body
  erw [Case.ofLawful_prog]
  unfold SimdRoundIntegralN.Frint64z.tail
  exact AccessExit.simdIntegralN R _ _ _ _ _ _ _

@[expose] noncomputable def formsFpSimdIntegral : List Form :=
  [SimdRoundIntegral.FrintAHalf.form,
   SimdRoundIntegral.FrintAVector.form,
   SimdRoundIntegral.FrintIHalf.form,
   SimdRoundIntegral.FrintIVector.form,
   SimdRoundIntegral.FrintMHalf.form,
   SimdRoundIntegral.FrintMVector.form,
   SimdRoundIntegral.FrintNHalf.form,
   SimdRoundIntegral.FrintNVector.form,
   SimdRoundIntegral.FrintPHalf.form,
   SimdRoundIntegral.FrintPVector.form,
   SimdRoundIntegral.FrintXHalf.form,
   SimdRoundIntegral.FrintXVector.form,
   SimdRoundIntegral.FrintZHalf.form,
   SimdRoundIntegral.FrintZVector.form,
   SimdRoundIntegralN.Frint32x.form,
   SimdRoundIntegralN.Frint32z.form,
   SimdRoundIntegralN.Frint64x.form,
   SimdRoundIntegralN.Frint64z.form]

theorem checkedFpSimdIntegral : CheckedAccess formsFpSimdIntegral := by
  refine CheckedAccess.cons (w := SimdRoundIntegral.FrintAHalf.witness) rfl accessSFrintAHalf ?_
  refine CheckedAccess.cons (w := SimdRoundIntegral.FrintAVector.witness) rfl accessSFrintAVector ?_
  refine CheckedAccess.cons (w := SimdRoundIntegral.FrintIHalf.witness) rfl accessSFrintIHalf ?_
  refine CheckedAccess.cons (w := SimdRoundIntegral.FrintIVector.witness) rfl accessSFrintIVector ?_
  refine CheckedAccess.cons (w := SimdRoundIntegral.FrintMHalf.witness) rfl accessSFrintMHalf ?_
  refine CheckedAccess.cons (w := SimdRoundIntegral.FrintMVector.witness) rfl accessSFrintMVector ?_
  refine CheckedAccess.cons (w := SimdRoundIntegral.FrintNHalf.witness) rfl accessSFrintNHalf ?_
  refine CheckedAccess.cons (w := SimdRoundIntegral.FrintNVector.witness) rfl accessSFrintNVector ?_
  refine CheckedAccess.cons (w := SimdRoundIntegral.FrintPHalf.witness) rfl accessSFrintPHalf ?_
  refine CheckedAccess.cons (w := SimdRoundIntegral.FrintPVector.witness) rfl accessSFrintPVector ?_
  refine CheckedAccess.cons (w := SimdRoundIntegral.FrintXHalf.witness) rfl accessSFrintXHalf ?_
  refine CheckedAccess.cons (w := SimdRoundIntegral.FrintXVector.witness) rfl accessSFrintXVector ?_
  refine CheckedAccess.cons (w := SimdRoundIntegral.FrintZHalf.witness) rfl accessSFrintZHalf ?_
  refine CheckedAccess.cons (w := SimdRoundIntegral.FrintZVector.witness) rfl accessSFrintZVector ?_
  refine CheckedAccess.cons (w := SimdRoundIntegralN.Frint32x.witness) rfl accessSFrint32x ?_
  refine CheckedAccess.cons (w := SimdRoundIntegralN.Frint32z.witness) rfl accessSFrint32z ?_
  refine CheckedAccess.cons (w := SimdRoundIntegralN.Frint64x.witness) rfl accessSFrint64x ?_
  refine CheckedAccess.cons (w := SimdRoundIntegralN.Frint64z.witness) rfl accessSFrint64z ?_
  exact CheckedAccess.nil

end
end IsaWitness.Std.Cycle.Proof
