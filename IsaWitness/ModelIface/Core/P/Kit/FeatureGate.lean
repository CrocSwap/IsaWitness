/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.FeatureGate.Defs
import IsaWitness.ModelIface.Core.P.Kit.FeatureGate.Defs
public import IsaWitness.ModelIface.Core.P.Kit.RangedBtiStep

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

namespace IsaWitness.Std.FeatureGate

theorem feature_agree (f : Feature) {r r' : Regs} {reads : List Loc} (h : Agree reads r r')
    (member : Loc.field .FeatureImpl ∈ reads) : featureAt r f = featureAt r' f := by
  have he := congrArg (fun r : Regs => r.FeatureImpl) (h _ member)
  exact featureAt_congr he f

-- CORE: a successful BTI check returns the original state; the failure path never reaches the body.
theorem state_of_end_ok (s t : State) (nrw : s.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt s.regs .FEAT_AA64EL0 = true) (h : __ArmCertEndOfDecode () s = .ok () t) : s =
        t := by
  cases hb : featureAt s.regs .FEAT_BTI
  · simpa only [eod_off s hb, EStateM.Result.ok.injEq, true_and] using h
  · rw [eod_on_btc s hb nrw aa64, btc_run s hb nrw aa64] at h
    cases fault : btiFault s
    · simpa only [fault, Bool.false_eq_true, ↓reduceIte, EStateM.Result.ok.injEq, true_and] using h
    · simp only [fault, ↓reduceIte, bteAt_run] at h
      obtain ⟨e, t', he⟩ := (ae_bte (pcBits s)).err s
      rw [he] at h
      contradiction

theorem move_after_end (f : Feature) (s : State) (yes no : SailM Unit)
    (nrw : s.regs.PSTATE.nRW = 0#1) (aa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => if featureAt s.regs f then yes else no) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => guard f yes no) s := by
  simp only [EStateM.bind]
  cases he : __ArmCertEndOfDecode () s
  · rename_i a t
    cases a
    have ht := state_of_end_ok s t nrw aa64 he
    subst t
    exact sail_ite_apply _ _ _ _
  · rfl

theorem step {F : Type} {f : Form} {E : BtiStep.ExecSpec F} {ks : List Nat} {enc : F → BitVec 32}
    {em ei eo hidx hfl} {body : F → SailM Unit}
    (decode : RangedBtiStep.DecodeEq enc body f ks) (exec : BtiStep.ExecEq body E) :
    StepTheorem (BtiStep.spec (f := f) E ks enc em ei eo hidx hfl) :=
  RangedBtiStep.step decode exec

end IsaWitness.Std.FeatureGate
