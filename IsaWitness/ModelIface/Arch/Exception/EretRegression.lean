/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.Stmts
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryFps
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.SimdAccess (lift_ok)

namespace IsaWitness.Std.Exception

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

omit hMF in
private def pre : State :=
  let s : State := default
  { s with regs := { s.regs with PSTATE := { s.regs.PSTATE with EL := 1#2, nRW := 0#1 } } }

omit hMF in
private def assertionMessage (r : EStateM.Result (Sail.Error exception) State Unit) : Option String
    :=
  match r with
  | .error (.Assertion message) _ => some message
  | _ => none

private theorem pre_assertion : assertionMessage (AArch64_ExceptionReturn 4#64 0#64 pre) =
    some "sail-inputs/03-v8_base.sail:4032.22-4032.23" := rfl

private theorem secureOnlyQuery (s : State) (el : BitVec 2)
    (hr : featureAt s.regs .FEAT_RME = false) (h3 : haveEL s.regs EL3 = false) :
    SecurityStateAtEL el s = .ok .SS_Secure (bumpState 503 s) := by
  have label : ((liftM (PreSail.occLabel 503) : SailME SecurityState ChoiceLabel) :
      SailM (Except (Sail.Error exception ⊕ SecurityState) ChoiceLabel)) s = .ok (.ok (nextLabel 503
          s))
        (bumpState 503 s) := lift_ok _ _ _ _ (occLabel_run _ _)
  have draw (l : ChoiceLabel) (t : State) : ((liftM (undefined_bitvector_at l 2) : SailME
      SecurityState (BitVec 2)) :
      SailM (Except (Sail.Error exception ⊕ SecurityState) (BitVec 2))) t =
      .ok (.ok (oracleChoiceSource.chooseAt (.bitvector 2) l t.choiceState)) t := lift_ok _ _ _ _
          rfl
  have feat (f : Feature) (t : State) : ((liftM (IsFeatureImplemented f) : SailME SecurityState
      Bool) :
      SailM (Except (Sail.Error exception ⊕ SecurityState) Bool)) t = .ok (.ok (featureAt t.regs f))
          t :=
    lift_ok _ _ _ _ (feature_run f t)
  have hel (level : BitVec 2) (t : State) : ((liftM (HaveEL level) : SailME SecurityState Bool) :
      SailM (Except (Sail.Error exception ⊕ SecurityState) Bool)) t = .ok (.ok (haveEL t.regs
          level)) t :=
    lift_ok _ _ _ _ (haveEL_run level t)
  have hso (t : State) : ((liftM (SecureOnlyImplementation ()) : SailME SecurityState Bool) :
      SailM (Except (Sail.Error exception ⊕ SecurityState) Bool)) t = .ok (.ok true) t :=
    lift_ok _ _ _ _ (secureOnly_run t)
  unfold SecurityStateAtEL SailME.run PreSail.PreSailME.run
  simp [hr, h3, HaveRME, bind, EStateM.bind, ExceptT.bind, ExceptT.run, ExceptT.mk,
    ExceptT.bindCont, label, draw, feat, hel, hso, pure, ExceptT.pure, EStateM.pure,
    bump_regs]

private theorem copy_feature (l : Loc) (a b : Regs) (h : l ≠ .field .FeatureImpl) :
    (l.copy a b).FeatureImpl = b.FeatureImpl := by
  cases l
  case field f => cases f <;> first | rfl | exact (h rfl).elim
  all_goals rfl

private theorem restore_feature (fp : Footprint) (a b : Regs)
    (h : Loc.field .FeatureImpl ∉ fp) :
    (fp.restore a b).FeatureImpl = b.FeatureImpl := by
  induction fp generalizing b with
  | nil => rfl
  | cons l fp ih =>
      have hh : Loc.field .FeatureImpl ≠ l ∧ Loc.field .FeatureImpl ∉ fp := by
        simpa only [List.mem_cons, not_or] using h
      change (Footprint.restore fp a (l.copy a b)).FeatureImpl = b.FeatureImpl
      rw [ih _ hh.2, copy_feature _ _ _ (Ne.symm hh.1)]

private theorem pre_catch : EretCatchQuiet brbeFp (.bBool .__InstructionStep) pre := by
  refine ⟨rfl, fun t frame => ?_⟩
  have feat := congrArg Regs.FeatureImpl frame
  rw [restore_feature _ _ _ (by decide)] at feat
  have feq (f : Feature) : featureAt t.regs f = featureAt pre.regs f := by
    unfold featureAt
    rw [feat]
  have hr : featureAt t.regs .FEAT_RME = false := (feq _).trans rfl
  have h3 : haveEL t.regs EL3 = false := by
    simpa [haveEL, EL0, EL1, EL2, EL3, feq] using (show haveEL pre.regs EL3 = false from rfl)
  exact ⟨.SS_Secure, bumpState 503 t, secureOnlyQuery t _ hr h3, rfl, rfl, rfl, rfl⟩


/-- The legacy context accepts a register file whose PSTATE selects AArch64 but whose
implementation does not advertise AArch64. The model rejects the return. -/
public theorem legacy_eret_no_total_receipt :
    ¬ ExceptionReturnReceipt brbeFp (.bBool .__InstructionStep) := by
  intro receipt
  have ctx : IsaWitness.Std.Exception.EretCtx 0#64 pre :=
    ⟨rfl, by decide, rfl, Or.inl rfl, Or.inl rfl, .SS_Secure, bumpState 503 pre,
      secureOnlyQuery pre _ rfl rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨_, _, t, _, _, run, _⟩ := receipt 4#64 0#64 pre ctx pre_catch
  have error := pre_assertion
  rw [run] at error
  cases error


end IsaWitness.Std.Exception
