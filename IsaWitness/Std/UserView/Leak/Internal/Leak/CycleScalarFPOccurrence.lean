/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePure
public import IsaWitness.Std.Forms.ScalarFP.SignValue
import all IsaWitness.Std.Forms.ScalarFP.SignValue
import all IsaWitness.Std.Forms.ScalarFP.Unpack
import all IsaWitness.Std.Forms.ScalarFP.Effects
import all IsaWitness.Std.Model.Run
import all IsaWitness.Std.Base.Schema
import all IsaWitness.Std.Base.Inventory
import all IsaWitness.Std.Forms.ScalarFP.Control

public section
namespace IsaWitness.Std.Leak
set_option linter.unusedSimpArgs false

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Forms.ScalarFP
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- The two reached FP operations read the same FPCR control word. -/
def PublicFPControl (left right : State) : Prop :=
  left.regs.FPCR = right.regs.FPCR

theorem PublicFPControl.intro {left right : State} (h : left.regs.FPCR = right.regs.FPCR) :
    PublicFPControl left right := h

theorem PublicFPControl.fpcrAt_eq {left right : State} (h : PublicFPControl left right) :
    fpcrAt left.regs = fpcrAt right.regs := by
  unfold fpcrAt
  exact congrArg (fun bits => bits &&& ~~~0xFFFFFFFFF80040F8#64) h

/-- With alternate handling off, the single-precision absolute-value computation on
positive zero advances the unconditional sign-operation occurrence. -/
theorem absZero_regular (real : Type) [SailReal real] (s : State) :
    ((Sign.value real false .single 0#32 0#64).lower (fun _ => .done)).run s =
      .ok () (bumpState 918 s) := by
  unfold Sign.value
  simp only [Effects.lower, Sign.site, Prog.run_bump, Effects.alternateFP, Bind.bind, Effects.bind]
  have off : (_get_FPCRType_AH 0#64 == 1#1) = false := by decide +kernel
  simp only [Prog.run_peek, off, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- Alternate handling of the same operand advances the unpack occurrences. -/
theorem absZero_alternate (real : Type) [SailReal real] (s : State)
    (afp : featureAt s.regs .FEAT_AFP = true) :
    ((Sign.value real false .single 0#32 2#64).lower (fun _ => .done)).run s =
      .ok () (BtiStep.bumpsState [918, 915, 916, 917, 909, 910, 911,
        900, 901, 902, 903, 904, 905, 906, 907, 908] s) := by
  unfold Sign.value
  simp only [Effects.lower, Sign.site, Prog.run_bump, Effects.alternateFP, Bind.bind, Effects.bind]
  simp only [Effects.lower, Prog.run_peek]
  have active : featureAt (bumpState 918 s).regs .FEAT_AFP = true := afp
  have gate : (featureAt (bumpState 918 s).regs .FEAT_AFP && (_get_FPCRType_AH 2#64 == 1#1)) = true := by
    rw [active]
    decide +kernel
  simp only [Bool.false_eq_true, ↓reduceIte, gate]
  simp (config := {decide := true}) only [unpackWithExceptions, unpackBase, unpackBits, Bind.bind,
    Effects.bind, Effects.sample, Effects.lower, Effects.alternateFP, Prog.run_choose,
    Prog.run_peek, Functor.map, Pure.pure, Format.bits, Sail.BitVec.length,
    Bool.false_eq_true, ↓reduceIte, Prog.run_done, BtiStep.bumpsState, List.foldl]
  have bitsPure (n : Nat) : (Undef.bits n).Pure := by
    apply undef_pure
    exact True.intro
  have realPure : (Undef.real : Undef real).Pure := by
    apply undef_pure
    exact True.intro
  let before915 := bumpState 918 s
  obtain ⟨_, draw915⟩ := Unpack.fpTypePure (nextLabel 915 before915) (bumpState 915 before915)
  erw [draw915]
  dsimp only
  let before916 := bumpState 915 before915
  obtain ⟨_, draw916⟩ := (bitsPure 1) (nextLabel 916 before916) (bumpState 916 before916)
  erw [draw916]
  dsimp only
  let before917 := bumpState 916 before916
  obtain ⟨_, draw917⟩ := realPure (nextLabel 917 before917) (bumpState 917 before917)
  erw [draw917]
  dsimp only
  let before909 := bumpState 917 before917
  obtain ⟨_, draw909⟩ := Unpack.fpTypePure (nextLabel 909 before909) (bumpState 909 before909)
  erw [draw909]
  dsimp only
  let before910 := bumpState 909 before909
  obtain ⟨_, draw910⟩ := (bitsPure 1) (nextLabel 910 before910) (bumpState 910 before910)
  erw [draw910]
  dsimp only
  let before911 := bumpState 910 before910
  obtain ⟨_, draw911⟩ := realPure (nextLabel 911 before911) (bumpState 911 before911)
  erw [draw911]
  dsimp only
  let before900 := bumpState 911 before911
  obtain ⟨_, draw900⟩ := (bitsPure 5) (nextLabel 900 before900) (bumpState 900 before900)
  erw [draw900]
  dsimp only
  let before901 := bumpState 900 before900
  obtain ⟨_, draw901⟩ := (bitsPure 11) (nextLabel 901 before901) (bumpState 901 before901)
  erw [draw901]
  dsimp only
  let before902 := bumpState 901 before901
  obtain ⟨_, draw902⟩ := (bitsPure 10) (nextLabel 902 before902) (bumpState 902 before902)
  erw [draw902]
  dsimp only
  let before903 := bumpState 902 before902
  obtain ⟨_, draw903⟩ := (bitsPure 52) (nextLabel 903 before903) (bumpState 903 before903)
  erw [draw903]
  dsimp only
  let before904 := bumpState 903 before903
  obtain ⟨_, draw904⟩ := realPure (nextLabel 904 before904) (bumpState 904 before904)
  erw [draw904]
  dsimp only
  let before905 := bumpState 904 before904
  obtain ⟨_, draw905⟩ := (bitsPure 1) (nextLabel 905 before905) (bumpState 905 before905)
  erw [draw905]
  dsimp only
  let before906 := bumpState 905 before905
  obtain ⟨_, draw906⟩ := Unpack.fpTypePure (nextLabel 906 before906) (bumpState 906 before906)
  erw [draw906]
  dsimp only
  let before907 := bumpState 906 before906
  obtain ⟨_, draw907⟩ := (bitsPure 8) (nextLabel 907 before907) (bumpState 907 before907)
  erw [draw907]
  dsimp only
  let before908 := bumpState 907 before907
  obtain ⟨_, draw908⟩ := (bitsPure 23) (nextLabel 908 before908) (bumpState 908 before908)
  erw [draw908]

theorem absZero_occurrence915_changes (s : State) :
    (BtiStep.bumpsState [918, 915, 916, 917, 909, 910, 911,
      900, 901, 902, 903, 904, 905, 906, 907, 908] s).choiceOcc.getD 915 0 =
      (bumpState 918 s).choiceOcc.getD 915 0 + 1 := by
  simp (config := {decide := true}) only [BtiStep.bumpsState, List.foldl, bumpState,
    Std.HashMap.getD_insert, Std.ExtHashMap.getD_insert, Bool.false_eq_true, ↓reduceIte]

theorem absZero_different_public_rest (real : Type) [SailReal real] (s : State)
    (afp : featureAt s.regs .FEAT_AFP = true) :
    ∃ left right,
      ((Sign.value real false .single 0#32 0#64).lower (fun _ => .done)).run s = .ok () left ∧
      ((Sign.value real false .single 0#32 2#64).lower (fun _ => .done)).run s = .ok () right ∧
      left.choiceOcc ≠ right.choiceOcc := by
  refine ⟨_, _, absZero_regular real s, absZero_alternate real s afp, ?_⟩
  intro same
  have eq := congrArg (fun m => m.getD 915 0) same
  rw [absZero_occurrence915_changes] at eq
  omega

end IsaWitness.Std.Leak
end
