/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.FaultCase387
public import IsaWitness.Std.Cycle.Proof.GprFpExit
public import IsaWitness.Std.Cycle.Proof.MoveExit
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
public import IsaWitness.Std.Forms.ScalarFP.ConvertForms
import all IsaWitness.Std.Forms.ScalarFP.ConvertForms
public import IsaWitness.Std.Forms.ScalarFP.FromIntScaledForms
import all IsaWitness.Std.Forms.ScalarFP.FromIntScaledForms
public import IsaWitness.Std.Forms.ScalarFP.ToIntForms
import all IsaWitness.Std.Forms.ScalarFP.ToIntForms
public import IsaWitness.Std.Forms.ScalarFP.ToIntScaledForms
import all IsaWitness.Std.Forms.ScalarFP.ToIntScaledForms
public import IsaWitness.Std.Forms.ScalarFP.ToFixedForms
import all IsaWitness.Std.Forms.ScalarFP.ToFixedForms
public import IsaWitness.Std.Forms.ScalarFP.JavaScriptToIntForm
import all IsaWitness.Std.Forms.ScalarFP.JavaScriptToIntForm
import all IsaWitness.Std.Forms.ScalarFP.SignValue.Defs
import all IsaWitness.Std.Forms.ScalarFP.ConvertValue
import all IsaWitness.Std.Forms.ScalarFP.ToIntValue
open Sail ArmFull IsaWitness.Std.Forms.ScalarFP
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section
open AccessExit

private theorem fromWidth {W : Footprint} {x : State} (real : Type) [SailReal real] [SailReal.Laws real]
    (bti : Bool) (fmt : Format) (unsigned : Bool) (d : Fin 32) (n : BitVec 5)
    (sf : BitVec 1) (scale : BitVec 6) :
    AccessExit W x (FromIntScaled.byWidth real bti fmt unsigned d n sf scale) := by
  have good (size : Convert.IntSize) (fraction : Fin size.bits) :
      AccessExit W x (FromIntScaled.accept real bti fmt unsigned d n size fraction) := by
    unfold FromIntScaled.accept
    apply eodW
    unfold Convert.programScaled
    apply fromInt
  unfold FromIntScaled.byWidth
  split
  · apply good
  split
  · apply good
  · exact eodW bti AccessExit.undefined

private theorem toWidth {W : Footprint} {x : State} (real : Type) [SailReal real] [SailReal.Laws real]
    (bti : Bool) (fmt : Format) (unsigned : Bool) (d : BitVec 5) (n : Fin 32)
    (sf : BitVec 1) (scale : BitVec 6) :
    AccessExit W x (ToIntScaled.byWidth real bti fmt unsigned d n sf scale) := by
  have good (size : Convert.IntSize) (fraction : Fin size.bits) :
      AccessExit W x (ToIntScaled.accept real bti fmt unsigned d n size fraction) := by
    unfold ToIntScaled.accept
    apply eodW
    unfold Forms.ScalarFP.ToInt.programScaled
    apply toIntCore
  unfold ToIntScaled.byWidth
  split
  · apply good
  split
  · apply good
  · exact eodW bti AccessExit.undefined

private theorem accessScvtf : AccessForm Scvtf.witness := by
  intro W x hs hd cs hc R _ _ v
  change Scvtf.Fields at v
  refine realCases (D := Scvtf.body) (v := v) hd hs ?_ cs hc
  intro b
  change AccessExit W x (Scvtf.body R b v)
  unfold Scvtf.body
  rw [Case.ofLawful_prog]
  apply closed.bumps
  have bad : AccessExit W x (ConvertForms.invalid b) := eodW b AccessExit.undefined
  have good (fmt : Format) : AccessExit W x (Scvtf.valid R b fmt v) := by
    unfold Scvtf.valid
    apply eodW
    unfold Convert.program
    apply fromInt
  unfold Scvtf.tail
  cases Format.select v.ftype with
  | none => exact bad
  | some f => cases f with
    | half => apply closed.test _ bad; apply good
    | single | double => apply good

private theorem accessUcvtf : AccessForm Ucvtf.witness := by
  intro W x hs hd cs hc R _ _ v
  change Ucvtf.Fields at v
  refine realCases (D := Ucvtf.body) (v := v) hd hs ?_ cs hc
  intro b
  change AccessExit W x (Ucvtf.body R b v)
  unfold Ucvtf.body
  rw [Case.ofLawful_prog]
  apply closed.bumps
  have bad : AccessExit W x (ConvertForms.invalid b) := eodW b AccessExit.undefined
  have good (fmt : Format) : AccessExit W x (Ucvtf.valid R b fmt v) := by
    unfold Ucvtf.valid
    apply eodW
    unfold Convert.program
    apply fromInt
  unfold Ucvtf.tail
  cases Format.select v.ftype with
  | none => exact bad
  | some f => cases f with
    | half => apply closed.test _ bad; apply good
    | single | double => apply good

private theorem accessFcvtzs : AccessForm Fcvtzs.witness := by
  intro W x hs hd cs hc R _ _ v
  change Fcvtzs.Fields at v
  refine realCases (D := Fcvtzs.body) (v := v) hd hs ?_ cs hc
  intro b
  change AccessExit W x (Fcvtzs.body R b v)
  unfold Fcvtzs.body
  rw [Case.ofLawful_prog]
  apply closed.bumps
  have bad : AccessExit W x (ToIntForms.invalid b) := eodW b AccessExit.undefined
  have good (fmt : Format) : AccessExit W x (Fcvtzs.valid R b fmt v) := by
    unfold Fcvtzs.valid
    apply eodW
    unfold Forms.ScalarFP.ToInt.program Forms.ScalarFP.ToInt.programWithRounding
    apply toIntCore
  unfold Fcvtzs.tail
  cases Format.select v.ftype with
  | none => exact bad
  | some f => cases f with
    | half => apply closed.test _ bad; apply good
    | single | double => apply good

private theorem accessFcvtzu : AccessForm Fcvtzu.witness := by
  intro W x hs hd cs hc R _ _ v
  change Fcvtzu.Fields at v
  refine realCases (D := Fcvtzu.body) (v := v) hd hs ?_ cs hc
  intro b
  change AccessExit W x (Fcvtzu.body R b v)
  unfold Fcvtzu.body
  rw [Case.ofLawful_prog]
  apply closed.bumps
  have bad : AccessExit W x (ToIntForms.invalid b) := eodW b AccessExit.undefined
  have good (fmt : Format) : AccessExit W x (Fcvtzu.valid R b fmt v) := by
    unfold Fcvtzu.valid
    apply eodW
    unfold Forms.ScalarFP.ToInt.program Forms.ScalarFP.ToInt.programWithRounding
    apply toIntCore
  unfold Fcvtzu.tail
  cases Format.select v.ftype with
  | none => exact bad
  | some f => cases f with
    | half => apply closed.test _ bad; apply good
    | single | double => apply good

private theorem accessFcvtas : AccessForm Fcvtas.witness := by
  intro W x hs hd cs hc R _ _ v
  change Fcvtas.Fields at v
  refine realCases (D := Fcvtas.body) (v := v) hd hs ?_ cs hc
  intro b
  change AccessExit W x (Fcvtas.body R b v)
  unfold Fcvtas.body
  rw [Case.ofLawful_prog]
  apply closed.bumps
  have bad : AccessExit W x (ToFixedForms.invalid b) := eodW b AccessExit.undefined
  have good (fmt : Format) : AccessExit W x (Fcvtas.valid R b fmt v) := by
    unfold Fcvtas.valid
    apply eodW
    unfold Forms.ScalarFP.ToInt.programWithRounding
    apply toIntCore
  unfold Fcvtas.tail
  cases Format.select v.ftype with
  | none => exact bad
  | some f => cases f with
    | half => apply closed.test _ bad; apply good
    | single | double => apply good

private theorem accessFcvtau : AccessForm Fcvtau.witness := by
  intro W x hs hd cs hc R _ _ v
  change Fcvtau.Fields at v
  refine realCases (D := Fcvtau.body) (v := v) hd hs ?_ cs hc
  intro b
  change AccessExit W x (Fcvtau.body R b v)
  unfold Fcvtau.body
  rw [Case.ofLawful_prog]
  apply closed.bumps
  have bad : AccessExit W x (ToFixedForms.invalid b) := eodW b AccessExit.undefined
  have good (fmt : Format) : AccessExit W x (Fcvtau.valid R b fmt v) := by
    unfold Fcvtau.valid
    apply eodW
    unfold Forms.ScalarFP.ToInt.programWithRounding
    apply toIntCore
  unfold Fcvtau.tail
  cases Format.select v.ftype with
  | none => exact bad
  | some f => cases f with
    | half => apply closed.test _ bad; apply good
    | single | double => apply good

private theorem accessFcvtms : AccessForm Fcvtms.witness := by
  intro W x hs hd cs hc R _ _ v
  change Fcvtms.Fields at v
  refine realCases (D := Fcvtms.body) (v := v) hd hs ?_ cs hc
  intro b
  change AccessExit W x (Fcvtms.body R b v)
  unfold Fcvtms.body
  rw [Case.ofLawful_prog]
  apply closed.bumps
  have bad : AccessExit W x (ToFixedForms.invalid b) := eodW b AccessExit.undefined
  have good (fmt : Format) : AccessExit W x (Fcvtms.valid R b fmt v) := by
    unfold Fcvtms.valid
    apply eodW
    unfold Forms.ScalarFP.ToInt.programWithRounding
    apply toIntCore
  unfold Fcvtms.tail
  cases Format.select v.ftype with
  | none => exact bad
  | some f => cases f with
    | half => apply closed.test _ bad; apply good
    | single | double => apply good

private theorem accessFcvtmu : AccessForm Fcvtmu.witness := by
  intro W x hs hd cs hc R _ _ v
  change Fcvtmu.Fields at v
  refine realCases (D := Fcvtmu.body) (v := v) hd hs ?_ cs hc
  intro b
  change AccessExit W x (Fcvtmu.body R b v)
  unfold Fcvtmu.body
  rw [Case.ofLawful_prog]
  apply closed.bumps
  have bad : AccessExit W x (ToFixedForms.invalid b) := eodW b AccessExit.undefined
  have good (fmt : Format) : AccessExit W x (Fcvtmu.valid R b fmt v) := by
    unfold Fcvtmu.valid
    apply eodW
    unfold Forms.ScalarFP.ToInt.programWithRounding
    apply toIntCore
  unfold Fcvtmu.tail
  cases Format.select v.ftype with
  | none => exact bad
  | some f => cases f with
    | half => apply closed.test _ bad; apply good
    | single | double => apply good

private theorem accessFcvtns : AccessForm Fcvtns.witness := by
  intro W x hs hd cs hc R _ _ v
  change Fcvtns.Fields at v
  refine realCases (D := Fcvtns.body) (v := v) hd hs ?_ cs hc
  intro b
  change AccessExit W x (Fcvtns.body R b v)
  unfold Fcvtns.body
  rw [Case.ofLawful_prog]
  apply closed.bumps
  have bad : AccessExit W x (ToFixedForms.invalid b) := eodW b AccessExit.undefined
  have good (fmt : Format) : AccessExit W x (Fcvtns.valid R b fmt v) := by
    unfold Fcvtns.valid
    apply eodW
    unfold Forms.ScalarFP.ToInt.programWithRounding
    apply toIntCore
  unfold Fcvtns.tail
  cases Format.select v.ftype with
  | none => exact bad
  | some f => cases f with
    | half => apply closed.test _ bad; apply good
    | single | double => apply good

private theorem accessFcvtnu : AccessForm Fcvtnu.witness := by
  intro W x hs hd cs hc R _ _ v
  change Fcvtnu.Fields at v
  refine realCases (D := Fcvtnu.body) (v := v) hd hs ?_ cs hc
  intro b
  change AccessExit W x (Fcvtnu.body R b v)
  unfold Fcvtnu.body
  rw [Case.ofLawful_prog]
  apply closed.bumps
  have bad : AccessExit W x (ToFixedForms.invalid b) := eodW b AccessExit.undefined
  have good (fmt : Format) : AccessExit W x (Fcvtnu.valid R b fmt v) := by
    unfold Fcvtnu.valid
    apply eodW
    unfold Forms.ScalarFP.ToInt.programWithRounding
    apply toIntCore
  unfold Fcvtnu.tail
  cases Format.select v.ftype with
  | none => exact bad
  | some f => cases f with
    | half => apply closed.test _ bad; apply good
    | single | double => apply good

private theorem accessFcvtps : AccessForm Fcvtps.witness := by
  intro W x hs hd cs hc R _ _ v
  change Fcvtps.Fields at v
  refine realCases (D := Fcvtps.body) (v := v) hd hs ?_ cs hc
  intro b
  change AccessExit W x (Fcvtps.body R b v)
  unfold Fcvtps.body
  rw [Case.ofLawful_prog]
  apply closed.bumps
  have bad : AccessExit W x (ToFixedForms.invalid b) := eodW b AccessExit.undefined
  have good (fmt : Format) : AccessExit W x (Fcvtps.valid R b fmt v) := by
    unfold Fcvtps.valid
    apply eodW
    unfold Forms.ScalarFP.ToInt.programWithRounding
    apply toIntCore
  unfold Fcvtps.tail
  cases Format.select v.ftype with
  | none => exact bad
  | some f => cases f with
    | half => apply closed.test _ bad; apply good
    | single | double => apply good

private theorem accessFcvtpu : AccessForm Fcvtpu.witness := by
  intro W x hs hd cs hc R _ _ v
  change Fcvtpu.Fields at v
  refine realCases (D := Fcvtpu.body) (v := v) hd hs ?_ cs hc
  intro b
  change AccessExit W x (Fcvtpu.body R b v)
  unfold Fcvtpu.body
  rw [Case.ofLawful_prog]
  apply closed.bumps
  have bad : AccessExit W x (ToFixedForms.invalid b) := eodW b AccessExit.undefined
  have good (fmt : Format) : AccessExit W x (Fcvtpu.valid R b fmt v) := by
    unfold Fcvtpu.valid
    apply eodW
    unfold Forms.ScalarFP.ToInt.programWithRounding
    apply toIntCore
  unfold Fcvtpu.tail
  cases Format.select v.ftype with
  | none => exact bad
  | some f => cases f with
    | half => apply closed.test _ bad; apply good
    | single | double => apply good

private theorem accessFromIntScaledScvtf : AccessForm FromIntScaled.Scvtf.witness := by
  intro W x hs hd cs hc R _ _ v
  change FromIntScaled.Scvtf.Fields at v
  refine realCases (D := FromIntScaled.Scvtf.body) (v := v) hd hs ?_ cs hc
  intro b
  change AccessExit W x (FromIntScaled.Scvtf.body R b v)
  unfold FromIntScaled.Scvtf.body
  rw [Case.ofLawful_prog]
  apply closed.bumps
  have bad : AccessExit W x (FromIntScaled.reject b) := eodW b AccessExit.undefined
  unfold FromIntScaled.Scvtf.tail
  cases Format.select v.ftype with
  | none => exact bad
  | some f => cases f with
    | half => apply closed.test _ bad; apply fromWidth
    | single | double => apply fromWidth

private theorem accessFromIntScaledUcvtf : AccessForm FromIntScaled.Ucvtf.witness := by
  intro W x hs hd cs hc R _ _ v
  change FromIntScaled.Ucvtf.Fields at v
  refine realCases (D := FromIntScaled.Ucvtf.body) (v := v) hd hs ?_ cs hc
  intro b
  change AccessExit W x (FromIntScaled.Ucvtf.body R b v)
  unfold FromIntScaled.Ucvtf.body
  rw [Case.ofLawful_prog]
  apply closed.bumps
  have bad : AccessExit W x (FromIntScaled.reject b) := eodW b AccessExit.undefined
  unfold FromIntScaled.Ucvtf.tail
  cases Format.select v.ftype with
  | none => exact bad
  | some f => cases f with
    | half => apply closed.test _ bad; apply fromWidth
    | single | double => apply fromWidth

private theorem accessToIntScaledFcvtzs : AccessForm ToIntScaled.Fcvtzs.witness := by
  intro W x hs hd cs hc R _ _ v
  change ToIntScaled.Fcvtzs.Fields at v
  refine realCases (D := ToIntScaled.Fcvtzs.body) (v := v) hd hs ?_ cs hc
  intro b
  change AccessExit W x (ToIntScaled.Fcvtzs.body R b v)
  unfold ToIntScaled.Fcvtzs.body
  rw [Case.ofLawful_prog]
  apply closed.bumps
  have bad : AccessExit W x (ToIntScaled.reject b) := eodW b AccessExit.undefined
  unfold ToIntScaled.Fcvtzs.tail
  cases Format.select v.ftype with
  | none => exact bad
  | some f => cases f with
    | half => apply closed.test _ bad; apply toWidth
    | single | double => apply toWidth

private theorem accessToIntScaledFcvtzu : AccessForm ToIntScaled.Fcvtzu.witness := by
  intro W x hs hd cs hc R _ _ v
  change ToIntScaled.Fcvtzu.Fields at v
  refine realCases (D := ToIntScaled.Fcvtzu.body) (v := v) hd hs ?_ cs hc
  intro b
  change AccessExit W x (ToIntScaled.Fcvtzu.body R b v)
  unfold ToIntScaled.Fcvtzu.body
  rw [Case.ofLawful_prog]
  apply closed.bumps
  have bad : AccessExit W x (ToIntScaled.reject b) := eodW b AccessExit.undefined
  unfold ToIntScaled.Fcvtzu.tail
  cases Format.select v.ftype with
  | none => exact bad
  | some f => cases f with
    | half => apply closed.test _ bad; apply toWidth
    | single | double => apply toWidth

private theorem accessFjcvtzs : AccessForm Fjcvtzs.witness := by
  intro W x hs hd cs hc R _ _ v
  change Fjcvtzs.Fields at v
  refine realCases (D := Fjcvtzs.body) (v := v) hd hs ?_ cs hc
  intro b
  unfold Fjcvtzs.body
  apply closed.bumps
  exact closed.test (eodW b (javascript (real := R) _ _)) (eodW b AccessExit.undefined)

@[expose] noncomputable def formsGprFp : List Form :=
  [Scvtf.form,
   Ucvtf.form,
   Fcvtzs.form,
   Fcvtzu.form,
   Fcvtas.form,
   Fcvtau.form,
   Fcvtms.form,
   Fcvtmu.form,
   Fcvtns.form,
   Fcvtnu.form,
   Fcvtps.form,
   Fcvtpu.form,
   FromIntScaled.Scvtf.form,
   FromIntScaled.Ucvtf.form,
   ToIntScaled.Fcvtzs.form,
   ToIntScaled.Fcvtzu.form,
   Fjcvtzs.form]

theorem checkedGprFp : CheckedAccess formsGprFp := by
  refine CheckedAccess.cons (w := Scvtf.witness) rfl accessScvtf ?_
  refine CheckedAccess.cons (w := Ucvtf.witness) rfl accessUcvtf ?_
  refine CheckedAccess.cons (w := Fcvtzs.witness) rfl accessFcvtzs ?_
  refine CheckedAccess.cons (w := Fcvtzu.witness) rfl accessFcvtzu ?_
  refine CheckedAccess.cons (w := Fcvtas.witness) rfl accessFcvtas ?_
  refine CheckedAccess.cons (w := Fcvtau.witness) rfl accessFcvtau ?_
  refine CheckedAccess.cons (w := Fcvtms.witness) rfl accessFcvtms ?_
  refine CheckedAccess.cons (w := Fcvtmu.witness) rfl accessFcvtmu ?_
  refine CheckedAccess.cons (w := Fcvtns.witness) rfl accessFcvtns ?_
  refine CheckedAccess.cons (w := Fcvtnu.witness) rfl accessFcvtnu ?_
  refine CheckedAccess.cons (w := Fcvtps.witness) rfl accessFcvtps ?_
  refine CheckedAccess.cons (w := Fcvtpu.witness) rfl accessFcvtpu ?_
  refine CheckedAccess.cons (w := FromIntScaled.Scvtf.witness) rfl accessFromIntScaledScvtf ?_
  refine CheckedAccess.cons (w := FromIntScaled.Ucvtf.witness) rfl accessFromIntScaledUcvtf ?_
  refine CheckedAccess.cons (w := ToIntScaled.Fcvtzs.witness) rfl accessToIntScaledFcvtzs ?_
  refine CheckedAccess.cons (w := ToIntScaled.Fcvtzu.witness) rfl accessToIntScaledFcvtzu ?_
  refine CheckedAccess.cons (w := Fjcvtzs.witness) rfl accessFjcvtzs ?_
  exact CheckedAccess.nil

@[expose] noncomputable def formsFpMoves : List Form :=
  [Fmov.form,
   Fcsel.form,
   FmovImm.form,
   FmovGen.form]

theorem checkedFpMoves : CheckedAccess formsFpMoves := by
  refine CheckedAccess.cons (w := Fmov.witness) rfl
    (by intro W x hs hd cs hc R _ _ v; exact AccessExit.fmovCases hd hs v cs hc) ?_
  refine CheckedAccess.cons (w := Fcsel.witness) rfl
    (by intro W x hs hd cs hc R _ _ v; exact AccessExit.fcselCases hd hs v cs hc) ?_
  refine CheckedAccess.cons (w := FmovImm.witness) rfl
    (by intro W x hs hd cs hc R _ _ v; exact AccessExit.fmovimmCases hd hs v cs hc) ?_
  refine CheckedAccess.cons (w := FmovGen.witness) rfl
    (by intro W x hs hd cs hc R _ _ v; exact AccessExit.fmovGenCases hd hs v cs hc) ?_
  exact CheckedAccess.nil

end
end IsaWitness.Std.Cycle.Proof
