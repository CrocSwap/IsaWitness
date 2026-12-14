/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Agreement.Internal.RegimeAgreement
public import IsaWitness.ModelIface.Step.Agreement.Internal.VectorEnableAgreement
public import IsaWitness.ModelIface.Step.Agreement.Internal.ExceptionLengthAgreement
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Copy
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Shared
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg.Defs
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.GprResult
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.GprResult
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.GprResult.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ExceptionVectorAgreement

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg IsaWitness.Std.Kit.Closure
    IsaWitness.Std.Kit.Closure.RL
open IsaWitness.Std.SimdAccess IsaWitness.Std.Regime
open IsaWitness.Std.UserView (ResRel agree_mono')
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

public section

private theorem agree_copy_whole {V : List Loc} {dst : Loc} {a b : Regs}
    (seed : Regs) (unique : ∀ l, overlap dst l = true → l = dst)
    (h : Agree V a b) : Agree V (dst.copy seed a) (dst.copy seed b) := by
  intro l hl
  cases he : overlap dst l with
  | true =>
    obtain rfl := unique l he
    rw [copy_src, copy_dst]
  | false =>
    have ha := Loc.copy_frame dst l he seed a l (by simp)
    have hb := Loc.copy_frame dst l he seed b l (by simp)
    exact agreeAt_trans (agreeAt_trans (agreeAt_symm ha) (h l hl)) hb


private theorem drawZeroUpper_agreement {V : List Loc} :
    ActionAgreement V SameNonRegs (ConstrainUnpredictableBool .Unpredictable_SVEZEROUPPER) := by
  intro s t ha hm
  have bump := sameNonRegs_bump 514 s t hm
  have oracle : s.choiceState = t.choiceState :=
    @congrArg State _ { s with regs := t.regs } t (fun u => u.choiceState) hm
  change ResRel V SameNonRegs
    (.ok (oracleChoiceSource.chooseAt .bool (nextLabel 514 s) s.choiceState) (bumpState 514 s))
    (.ok (oracleChoiceSource.chooseAt .bool (nextLabel 514 t) t.choiceState) (bumpState 514 t))
  rw [bump.2, oracle]
  exact ⟨rfl, ha, bump.1⟩

private theorem assert_agreement {V : List Loc} (p : Bool) (msg : String) :
    ActionAgreement V SameNonRegs (ArmFull.assert p msg) := by
  cases p
  · exact ActionAgreement.throw (.Assertion msg)
  · exact ActionAgreement.pure ()

private def zTransform (i : Fin 32) (f : BitVec 2048 → BitVec 2048) : SailM Unit := do
  let z ← readReg Register._Z
  writeReg Register._Z (z.set i (f z[i]))

private theorem zTransform_run (i : Fin 32) (f : BitVec 2048 → BitVec 2048) (s : State) :
    zTransform i f s =
      .ok () { s with regs := SimdReg.updateZ i (f s.regs._Z[i]) s.regs } := rfl

private theorem zTransform_agreement {V : List Loc} (i : Fin 32) (read : Loc.z i ∈ V)
    (f : BitVec 2048 → BitVec 2048) : ActionAgreement V SameNonRegs (zTransform i f) := by
  intro s t ha hm
  have same := SimdReg.agree_Z ha i read
  rw [zTransform_run, zTransform_run, same]
  refine ⟨rfl, ?_, sameNonRegs_regs _ _ _ _ hm⟩
  have ov : OverlapOK V [.z i] := by
    intro l _ w hw hov
    rw [List.mem_singleton] at hw
    subst w
    cases l <;> simp_all [overlap, beq_iff_eq]
  let new := f t.regs._Z[i]
  apply agree_frame (fun _ h => h) ov (SimdReg.updateZ_frames i new) (SimdReg.updateZ_frames i new)
      ha
  intro l hl
  rw [List.mem_singleton] at hl
  subst l
  simp [Loc.copy, SimdReg.updateZ]


private theorem vectorUpdate_at {α : Type} {n : Nat} (xs : Vector α n) (i : Fin n) (v : α) :
    vectorUpdate xs i.val v = xs.set i v := by
  simp [vectorUpdate, Vector.set!, Array.setIfInBounds, Array.set]

private def pUpdate (i : Fin 16) (f : BitVec 256 → BitVec 256) (r : Regs) : Regs :=
  { r with _P := r._P.set i (f r._P[i]) }

private def pTransform (i : Fin 16) (f : BitVec 256 → BitVec 256) : SailM Unit := do
  let p ← readReg Register._P
  writeReg Register._P (p.set i (f p[i]))

private theorem pTransform_run (i : Fin 16) (f : BitVec 256 → BitVec 256) (s : State) :
    pTransform i f s = .ok () { s with regs := pUpdate i f s.regs } := rfl

private theorem pTransform_agreement {V : List Loc} (i : Fin 16) (read : Loc.p i ∈ V)
    (f : BitVec 256 → BitVec 256) : ActionAgreement V SameNonRegs (pTransform i f) := by
  intro s t ha hm
  rw [pTransform_run, pTransform_run]
  refine ⟨rfl, ?_, sameNonRegs_regs _ _ _ _ hm⟩
  have raw := congrArg (fun x : Regs => x._P[i]) (ha (.p i) read)
  have same : s.regs._P[i] = t.regs._P[i] := by simpa [Loc.copy] using raw
  let w := pUpdate i f s.regs
  have lhs : (Loc.p i).copy w s.regs = pUpdate i f s.regs := by simp [w, pUpdate, Loc.copy]
  have rhs : (Loc.p i).copy w t.regs = pUpdate i f t.regs := by simp [w, pUpdate, Loc.copy, same]
  simpa only [lhs, rhs] using agree_copy_whole (dst := .p i) w (fun l h => by
    cases l <;> simp_all [overlap, beq_iff_eq]) ha

private def ffrUpdate (f : BitVec 256 → BitVec 256) (r : Regs) : Regs :=
  Register._FFR.set (f r._FFR) r

private def ffrTransform (f : BitVec 256 → BitVec 256) : SailM Unit := do
  let p ← readReg Register._FFR
  writeReg Register._FFR (f p)

private theorem ffrTransform_run (f : BitVec 256 → BitVec 256) (s : State) :
    ffrTransform f s = .ok () { s with regs := ffrUpdate f s.regs } := rfl

private theorem ffrTransform_agreement {V : List Loc} (read : Loc.field .«_FFR» ∈ V)
    (f : BitVec 256 → BitVec 256) : ActionAgreement V SameNonRegs (ffrTransform f) := by
  intro s t ha hm
  rw [ffrTransform_run, ffrTransform_run]
  refine ⟨rfl, ?_, sameNonRegs_regs _ _ _ _ hm⟩
  let l : Loc := .field .«_FFR»
  have same : s.regs._FFR = t.regs._FFR :=
    @congrArg Regs _ (l.copy s.regs t.regs) t.regs Regs._FFR (ha l read)
  let w := ffrUpdate f s.regs
  have lhs : l.copy w s.regs = ffrUpdate f s.regs := rfl
  have rhs : l.copy w t.regs = ffrUpdate f t.regs := by
    change Register._FFR.set (f s.regs._FFR) t.regs = _
    rw [same]
    rfl
  simpa only [lhs, rhs] using agree_copy_whole (dst := l) w (fun k h => by
    cases k <;> simp_all [l, overlap, beq_iff_eq]) ha


private theorem ActionAgreement.intLoop {β : Type} {V : List Loc}
    (r : IntRange) (body : (i : Int) → i ∈ r → β → SailM (ForInStep β))
    (step : ∀ i h b, ActionAgreement V SameNonRegs (body i h b))
    (init : β) (i : Int) (valid : (i - r.start) % r.step = 0) :
    ActionAgreement V SameNonRegs (IntRange.forIn'.loop r body init i valid) := by
  induction init, i, valid using IntRange.forIn'.loop.induct r with
  | case1 b i hi hm ih =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left hm]
    refine ActionAgreement.bind (step _ _ _) (fun out => ?_)
    cases out with
    | done b => exact ActionAgreement.pure b
    | yield b => exact ih b
  | case2 b i hi hm =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right hm]
    exact ActionAgreement.pure b


private theorem indexOfRange {stop : Int} {n : Int} (hn : n ∈ [0:stop:1]i) :
    0 ≤ n ∧ n ≤ stop := by
  change (if (1 : Int) > 0 then 0 ≤ n ∧ n ≤ stop else stop ≤ n ∧ n ≤ 0) ∧ (n - 0) % 1 = 0 at hn
  simpa using hn


private def resetZRows : SailM Unit := do
  let mut u := ()
  for k in [0:31:1]i do
    let () := u
    u ← do
      let rs ← readReg Register._Z
      writeReg Register._Z (vectorUpdate rs (Sail.Int.toNatChecked k)
        (Sail.BitVec.castWidth (m := 2048) (Zeros (n := MAX_VL))))
  pure u

private def truncateZRows (len : Int) : SailM Unit := do
  let mut u := ()
  for k in [0:31:1]i do
    let () := u
    u ← do
      let zero ← ConstrainUnpredictableBool .Unpredictable_SVEZEROUPPER
      if zero then do
        let rs ← readReg Register._Z
        let old ← readReg Register._Z
        writeReg Register._Z (vectorUpdate rs (Sail.Int.toNatChecked k)
          (Sail.BitVec.castWidth (m := 2048) (Sail.BitVec.zeroExtend
            (Sail.BitVec.extractLsb (old[Sail.Int.toNatChecked k]!)
             (Sail.Int.toNatChecked (len - 1)) 0) MAX_VL)))
      else pure ()
  pure u

private theorem resetZRows_agreement {V : List Loc} (reads : ∀ i, Loc.z i ∈ V) :
    ActionAgreement V SameNonRegs resetZRows := by
  unfold resetZRows
  simp only [bind_pure]
  apply ActionAgreement.intLoop
  intro k hk u
  obtain ⟨lo, hi⟩ := indexOfRange hk
  let i : Fin 32 := ⟨k.toNat, by omega⟩
  have iEq : (i.val : Int) = k := Int.toNat_of_nonneg lo
  cases u
  rw [← iEq]
  have step : (do
      let rs ← readReg Register._Z
      writeReg Register._Z (vectorUpdate rs (Sail.Int.toNatChecked (i.val : Int))
        (Sail.BitVec.castWidth (m := 2048) (Zeros (n := MAX_VL)))) : SailM Unit) =
      zTransform i (fun _ => Sail.BitVec.castWidth (Zeros (n := MAX_VL))) := by
    funext state
    unfold zTransform
    simp only [bind, EStateM.bind, PreSail.readReg_apply, Sail.Int.toNatChecked, Int.toNatChecked,
      Int.natCast_nonneg, Int.toNat_natCast, ite_true, vectorUpdate_at (i := i)]
  have h := step.symm ▸ zTransform_agreement i (reads i)
      (fun _ => Sail.BitVec.castWidth (Zeros (n := MAX_VL)))
  simpa only [bind_assoc]
      using (ActionAgreement.bind h (fun v => ActionAgreement.pure (ForInStep.yield v)))

private theorem truncateZRows_agreement {V : List Loc} (reads : ∀ i, Loc.z i ∈ V) (len : Int) :
    ActionAgreement V SameNonRegs (truncateZRows len) := by
  unfold truncateZRows
  simp only [bind_pure]
  apply ActionAgreement.intLoop
  intro k hk u
  obtain ⟨lo, hi⟩ := indexOfRange hk
  let i : Fin 32 := ⟨k.toNat, by omega⟩
  have iEq : (i.val : Int) = k := Int.toNat_of_nonneg lo
  cases u
  rw [← iEq]
  refine ActionAgreement.bind drawZeroUpper_agreement (fun zero => ?_)
  cases zero
  · exact ActionAgreement.pure _
  · simp only [ite_true]
    have step : (do
        let rs ← readReg Register._Z
        let old ← readReg Register._Z
        writeReg Register._Z (vectorUpdate rs (Sail.Int.toNatChecked (i.val : Int))
          (Sail.BitVec.castWidth (m := 2048) (Sail.BitVec.zeroExtend
            (Sail.BitVec.extractLsb (old[Sail.Int.toNatChecked (i.val : Int)]!)
             (Sail.Int.toNatChecked (len - 1)) 0) MAX_VL))) : SailM Unit) =
        zTransform i (fun v => Sail.BitVec.castWidth
          (Sail.BitVec.zeroExtend (Sail.BitVec.extractLsb v (Sail.Int.toNatChecked (len - 1)) 0)
           MAX_VL)) := by
      funext state
      unfold zTransform
      simp only [bind, EStateM.bind, PreSail.readReg_apply, Sail.Int.toNatChecked, Int.toNatChecked,
        Int.natCast_nonneg, Int.toNat_natCast, ite_true, vectorUpdate_at (i := i), i.isLt,
            getElem!_pos]
      rfl
    have h := step.symm ▸ zTransform_agreement i (reads i) (fun v => Sail.BitVec.castWidth
      (Sail.BitVec.zeroExtend (Sail.BitVec.extractLsb v (Sail.Int.toNatChecked (len - 1)) 0)
       MAX_VL))
    simpa only [bind_assoc]
        using (ActionAgreement.bind h (fun v => ActionAgreement.pure (ForInStep.yield v)))

private def resetPRows : SailM Unit := do
  let mut u := ()
  for k in [0:15:1]i do
    let () := u
    u ← do
      let rs ← readReg Register._P
      writeReg Register._P (vectorUpdate rs (Sail.Int.toNatChecked k)
        (Sail.BitVec.castWidth (m := 256) (Zeros (n := MAX_PL))))
  pure u

private def truncatePRows (len : Int) : SailM Unit := do
  let mut u := ()
  for k in [0:15:1]i do
    let () := u
    u ← do
      let zero ← ConstrainUnpredictableBool .Unpredictable_SVEZEROUPPER
      if zero then do
        let rs ← readReg Register._P
        let old ← readReg Register._P
        writeReg Register._P (vectorUpdate rs (Sail.Int.toNatChecked k)
          (Sail.BitVec.castWidth (m := 256) (Sail.BitVec.zeroExtend
            (Sail.BitVec.extractLsb (old[Sail.Int.toNatChecked k]!)
             (Sail.Int.toNatChecked (len - 1)) 0) MAX_PL)))
      else pure ()
  pure u

private theorem resetPRows_agreement {V : List Loc} (reads : ∀ i, Loc.p i ∈ V) :
    ActionAgreement V SameNonRegs resetPRows := by
  unfold resetPRows
  simp only [bind_pure]
  apply ActionAgreement.intLoop
  intro k hk u
  obtain ⟨lo, hi⟩ := indexOfRange hk
  let i : Fin 16 := ⟨k.toNat, by omega⟩
  have iEq : (i.val : Int) = k := Int.toNat_of_nonneg lo
  cases u
  rw [← iEq]
  have step : (do
      let rs ← readReg Register._P
      writeReg Register._P (vectorUpdate rs (Sail.Int.toNatChecked (i.val : Int))
        (Sail.BitVec.castWidth (m := 256) (Zeros (n := MAX_PL)))) : SailM Unit) =
      pTransform i (fun _ => Sail.BitVec.castWidth (Zeros (n := MAX_PL))) := by
    funext state
    unfold pTransform
    simp only [bind, EStateM.bind, PreSail.readReg_apply, Sail.Int.toNatChecked, Int.toNatChecked,
      Int.natCast_nonneg, Int.toNat_natCast, ite_true, vectorUpdate_at (i := i)]
  have h := step.symm ▸ pTransform_agreement i (reads i)
      (fun _ => Sail.BitVec.castWidth (Zeros (n := MAX_PL)))
  simpa only [bind_assoc]
      using (ActionAgreement.bind h (fun v => ActionAgreement.pure (ForInStep.yield v)))

private theorem truncatePRows_agreement {V : List Loc} (reads : ∀ i, Loc.p i ∈ V) (len : Int) :
    ActionAgreement V SameNonRegs (truncatePRows len) := by
  unfold truncatePRows
  simp only [bind_pure]
  apply ActionAgreement.intLoop
  intro k hk u
  obtain ⟨lo, hi⟩ := indexOfRange hk
  let i : Fin 16 := ⟨k.toNat, by omega⟩
  have iEq : (i.val : Int) = k := Int.toNat_of_nonneg lo
  cases u
  rw [← iEq]
  refine ActionAgreement.bind drawZeroUpper_agreement (fun zero => ?_)
  cases zero
  · exact ActionAgreement.pure _
  · simp only [ite_true]
    have step : (do
        let rs ← readReg Register._P
        let old ← readReg Register._P
        writeReg Register._P (vectorUpdate rs (Sail.Int.toNatChecked (i.val : Int))
          (Sail.BitVec.castWidth (m := 256) (Sail.BitVec.zeroExtend
            (Sail.BitVec.extractLsb (old[Sail.Int.toNatChecked (i.val : Int)]!)
             (Sail.Int.toNatChecked (len - 1)) 0) MAX_PL))) : SailM Unit) =
        pTransform i (fun v => Sail.BitVec.castWidth
          (Sail.BitVec.zeroExtend (Sail.BitVec.extractLsb v (Sail.Int.toNatChecked (len - 1)) 0)
           MAX_PL)) := by
      funext state
      unfold pTransform
      simp only [bind, EStateM.bind, PreSail.readReg_apply, Sail.Int.toNatChecked, Int.toNatChecked,
        Int.natCast_nonneg, Int.toNat_natCast, ite_true, vectorUpdate_at (i := i), i.isLt,
            getElem!_pos]
      rfl
    have h := step.symm ▸ pTransform_agreement i (reads i) (fun v => Sail.BitVec.castWidth
      (Sail.BitVec.zeroExtend (Sail.BitVec.extractLsb v (Sail.Int.toNatChecked (len - 1)) 0)
       MAX_PL))
    simpa only [bind_assoc]
        using (ActionAgreement.bind h (fun v => ActionAgreement.pure (ForInStep.yield v)))

private theorem resetFfr_agreement {V : List Loc} (read : Loc.field .«_FFR» ∈ V) :
    ActionAgreement V SameNonRegs
      (writeReg Register._FFR (Sail.BitVec.castWidth (m := 256) (Zeros (n := MAX_PL))) : SailM Unit)
          := by
  have f : ffrTransform (fun _ => Sail.BitVec.castWidth (m := 256) (Zeros (n := MAX_PL))) =
      (writeReg Register._FFR (Sail.BitVec.castWidth (m := 256) (Zeros (n := MAX_PL))) : SailM Unit)
          := by
    funext s
    rfl
  rw [← f]
  exact ffrTransform_agreement read _

theorem resetSVEState_agreement {V : List Loc} (zs : ∀ i, Loc.z i ∈ V) (ps : ∀ i, Loc.p i ∈ V)
    (ffr : Loc.field .«_FFR» ∈ V)
    (fpsr : ∀ v, ActionAgreement V SameNonRegs (writeReg Register.FPSR v : SailM Unit)) :
    ActionAgreement V SameNonRegs (ResetSVEState ()) := by
  unfold ResetSVEState
  exact ActionAgreement.bind (resetZRows_agreement zs) (fun _ =>
    ActionAgreement.bind (resetPRows_agreement ps) (fun _ =>
      ActionAgreement.bind (resetFfr_agreement ffr) (fun _ => fpsr _)))

private theorem fieldWhole (f : RField) (l : Loc) (h : overlap (.field f) l = true) :
    l = .field f := by
  cases l <;> simp_all [overlap, beq_iff_eq]

private theorem writeSingle {α : Type} {V : List Loc} (dst : Loc) (r : RegisterRef Regs α)
    (value : α) (unique : ∀ l, overlap dst l = true → l = dst)
    (copy : ∀ a b, dst.copy (r.set value a) b = r.set value b) :
    ActionAgreement V SameNonRegs (writeReg r value : SailM PUnit) := by
  intro s t ha hm
  refine ⟨rfl, ?_, sameNonRegs_regs _ _ _ _ hm⟩
  have agree := agree_copy_whole (r.set value s.regs) unique ha
  simpa only [copy] using agree


private theorem readZA_agreement {V : List Loc} (za : Loc.field .«_ZA» ∈ V) {a b : Regs}
    (h : Agree V a b) : Register._ZA.get a = Register._ZA.get b :=
  @congrArg Regs _ ((Loc.field .«_ZA»).copy a b) b Regs._ZA (h _ za)

private theorem readFFR_agreement {V : List Loc} (ffr : Loc.field .«_FFR» ∈ V) {a b : Regs}
    (h : Agree V a b) : Register._FFR.get a = Register._FFR.get b :=
  @congrArg Regs _ ((Loc.field .«_FFR»).copy a b) b Regs._FFR (h _ ffr)

private theorem writeZA_agreement {V : List Loc} (v : Vector (BitVec 2048) 256) :
    ActionAgreement V SameNonRegs (writeReg Register._ZA v : SailM Unit) :=
  writeSingle (.field .«_ZA») Register._ZA v (fieldWhole .«_ZA») (fun _ _ => rfl)

private theorem writeFFR_agreement {V : List Loc} (v : BitVec 256) :
    ActionAgreement V SameNonRegs (writeReg Register._FFR v : SailM Unit) :=
  writeSingle (.field .«_FFR») Register._FFR v (fieldWhole .«_FFR») (fun _ _ => rfl)

section
attribute [local irreducible] ActionAgreement

set_option maxHeartbeats 680000 in
theorem maybeZeroSVEUppers_agreement {V : List Loc}
    (pstate : ∀ l ∈ Mem.CallFootprintCore.allPStateLocs, l ∈ V) (feat : Loc.field .FeatureImpl ∈ V)
    (hcr : Loc.bBitVec_64 .HCR_EL2 ∈ V)
    (zs : ∀ i, Loc.z i ∈ V) (ps : ∀ i, Loc.p i ∈ V) (ffr : Loc.field .«_FFR» ∈ V)
        (za : Loc.field .«_ZA» ∈ V)
    (vl : ActionAgreement V SameNonRegs (CurrentVL_read ()))
    (svl : ActionAgreement V SameNonRegs (CurrentSVL_read ()))
    (maxSvl : ActionAgreement V SameNonRegs (MaxImplementedSVL ()))
    (fp : ∀ el, ActionAgreement V SameNonRegs (IsFPEnabled el))
    (sve : ∀ el, ActionAgreement V SameNonRegs (IsSVEEnabled el))
    (a32 : ∀ el, ActionAgreement V SameNonRegs (ELUsingAArch32 el))
    (el2 : ActionAgreement V SameNonRegs (EL2Enabled ()))
    (el : BitVec 2) : ActionAgreement V SameNonRegs (MaybeZeroSVEUppers el) := by
  have c := agreeClosed V
  have hZ len := truncateZRows_agreement zs len
  have hP len := truncatePRows_agreement ps len
  simp only [truncateZRows, truncatePRows, bind_pure] at hZ hP
  have hFeat : ActionAgreement V SameNonRegs (HaveSME ()) := feature_agreement feat .FEAT_SME
  have hChoice (which : Unpredictable) : ActionAgreement V SameNonRegs
      (ConstrainUnpredictableBool which) :=
    drawZeroUpper_agreement
  unfold MaybeZeroSVEUppers
  refine ActionAgreement.bind (ActionAgreement.bind (c.occLabel 682) (fun label =>
    c.chooseAt .bool label)) (fun _ => ?_)
  repeat'
    first
    | (ev_head ForIn.forIn; first | exact hZ _ | exact hP _)
    | rl_heads c resolving (intro a b ha; first
        | exact readZA_agreement za ha
        | exact readFFR_agreement ffr ha
        | exact allPstate_agree ha pstate
        | exact agree_b64 ha .HCR_EL2 hcr)
    | (ev_head ArmFull.readReg; apply c.readReg; intro a b ha; first
        | exact readZA_agreement za ha
        | exact readFFR_agreement ffr ha
        | exact allPstate_agree ha pstate
        | exact agree_b64 ha .HCR_EL2 hcr)
    | (ev_head ArmFull.writeReg; first | exact writeZA_agreement _ | exact writeFFR_agreement _)
    | (ev_head PreSail.writeReg; first | exact writeZA_agreement _ | exact writeFFR_agreement _)
    | (ev_head IsFPEnabled; exact fp _)
    | (ev_head IsSVEEnabled; exact sve _)
    | (ev_head ELUsingAArch32; exact a32 _)
    | (ev_head EL2Enabled; exact el2)
    | (ev_head CurrentVL_read; exact vl)
    | (ev_head CurrentSVL_read; exact svl)
    | (ev_head MaxImplementedSVL; exact maxSvl)
    | (ev_head HaveSME; exact hFeat)
    | (ev_head ConstrainUnpredictableBool; exact hChoice _)
    | (ev_head ArmFull.assert; exact assert_agreement _ _)
    | (ev_head undefined_bool_at; exact (c.chooseAt (.bool) _))


private def rowIndex (n : Nat) : Fin 31 := ⟨min n 30, by omega⟩

private theorem registerRef_row (n : Nat) :
    register_ref n = Regs.ref_gpr (rowIndex n).val (rowIndex n).isLt := by
  unfold register_ref
  split <;> try rfl
  have le : 30 ≤ n := by
    apply Decidable.byContradiction
    intro hn
    have small : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n =
        10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20
            ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 :=
      by omega
    rcases small with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 |
        h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 |
            h29 <;> contradiction
  simp only [rowIndex, Nat.min_eq_right le]


private def updateGprBits (r : RegisterRef Regs (BitVec 64)) (hi lo : Nat)
    (v : BitVec (hi - lo + 1)) : SailM Unit := do
  let old ← readReg r
  writeReg r (Sail.BitVec.castWidth (m := 64) (Sail.BitVec.updateSubrange old hi lo
    (Sail.BitVec.castWidth v)))

private theorem setRGprBits_source (n : Nat) (hi lo : Nat) (v : BitVec (hi - lo + 1)) :
    set_R_bits n hi lo v =
      updateGprBits (register_ref n) hi lo (Sail.BitVec.castWidth (m := hi - lo + 1) v) := by
  unfold set_R_bits write_gpr_bits register_ref
  split <;> rfl

private theorem gprBitsAgreement {V : List Loc} (gs : ∀ i, Loc.gpr i ∈ V)
    (n hi lo : Nat) (v : BitVec (hi - lo + 1)) :
    ActionAgreement V SameNonRegs (set_R_bits n hi lo v) := by
  rw [setRGprBits_source, registerRef_row]
  unfold updateGprBits
  let i := rowIndex n
  let r := Regs.ref_gpr i.val i.isLt
  refine ActionAgreement.bind ((agreeClosed V).readReg r (fun a b ha => agree_gpr ha i (gs i)))
      (fun old => ?_)
  apply writeSingle (.gpr i) r
  · intro l h
    cases l <;> simp_all [overlap, beq_iff_eq]
  · intro a b
    simp [Loc.copy, r, Regs.ref_gpr]

theorem gprWrite {V : List Loc} (n : Nat) (v : BitVec 64) :
    ActionAgreement V SameNonRegs (write_gpr n v) := by
  have source : write_gpr n v = (writeReg (register_ref n) v : SailM Unit) := by
    unfold write_gpr register_ref
    split <;> rfl
  rw [source, registerRef_row]
  let i := rowIndex n
  let r := Regs.ref_gpr i.val i.isLt
  apply writeSingle (.gpr i) r
  · intro l h
    cases l <;> simp_all [overlap, beq_iff_eq]
  · intro a b
    simp [Loc.copy, r, Regs.ref_gpr]

theorem gprWriteBits {V : List Loc} (gs : ∀ i, Loc.gpr i ∈ V)
    (n hi lo : Nat) (v : BitVec (hi - lo + 1)) :
    ActionAgreement V SameNonRegs
      (write_gpr_bits n hi lo v) := by
  have source : write_gpr_bits n hi lo v = updateGprBits (register_ref n) hi lo v := by
    unfold write_gpr_bits register_ref updateGprBits
    split <;> rfl
  rw [source, registerRef_row]
  unfold updateGprBits
  let i := rowIndex n
  let r := Regs.ref_gpr i.val i.isLt
  refine ActionAgreement.bind ((agreeClosed V).readReg r (fun a b ha => agree_gpr ha i (gs i)))
      (fun old => ?_)
  apply writeSingle (.gpr i) r
  · intro l h
    cases l <;> simp_all [overlap, beq_iff_eq]
  · intro a b
    simp [Loc.copy, r, Regs.ref_gpr]

private theorem initialGprDraw {V : List Loc} :
    ActionAgreement V SameNonRegs (do undefined_bool_at (← occLabel 670) () : SailM Bool) :=
  ActionAgreement.bind ((agreeClosed V).occLabel 670) (fun l => (agreeClosed V).chooseAt .bool l)

set_option maxHeartbeats 440000 in
theorem maybeZeroGprUppers_agreement {V : List Loc} (gs : ∀ i, Loc.gpr i ∈ V)
    (pstate : ∀ l ∈ Mem.CallFootprintCore.allPStateLocs, l ∈ V)
    (a3264 : ActionAgreement V SameNonRegs (UsingAArch32 ()))
    (elA32 : ∀ el, ActionAgreement V SameNonRegs (ELUsingAArch32 el))
    (el2 : ActionAgreement V SameNonRegs (EL2Enabled ())) :
    ActionAgreement V SameNonRegs (AArch64_MaybeZeroRegisterUppers ()) := by
  have c := agreeClosed V
  have hChoice (which : Unpredictable) : ActionAgreement V SameNonRegs
      (ConstrainUnpredictableBool which) :=
    drawZeroUpper_agreement
  unfold AArch64_MaybeZeroRegisterUppers
  refine ActionAgreement.bind a3264 (fun isA32 => ?_)
  refine ActionAgreement.bind (assert_agreement isA32 _) (fun _ => ?_)
  refine ActionAgreement.bind initialGprDraw (fun _ => ?_)
  repeat'
    first
    | rl_heads c resolving (intro a b h; exact allPstate_agree h pstate)
    | (ev_head ArmFull.readReg; apply c.readReg; intro a b ha; exact allPstate_agree ha pstate)
    | (ev_head EL2Enabled; exact el2)
    | (ev_head ELUsingAArch32; exact elA32 _)
    | (ev_head ConstrainUnpredictableBool; exact hChoice _)
    | (ev_head set_R_bits; exact gprBitsAgreement gs _ _ _ _)

end


@[expose] public def vectorReads : List Loc :=
  ((((lengthReads ++ enableReads) ++ [.field .«_ZA», .field .«_FFR»]) ++
    List.ofFn (n := 32) Loc.z) ++ List.ofFn (n := 16) Loc.p) ++ List.ofFn (n := 31) Loc.gpr

private theorem memLength {V : List Loc} (mem : ∀ l ∈ vectorReads, l ∈ V) :
    ∀ l ∈ lengthReads, l ∈ V :=
  fun l h => mem l (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ h)))))

private theorem memEnable {V : List Loc} (mem : ∀ l ∈ vectorReads, l ∈ V) :
    ∀ l ∈ enableReads, l ∈ V :=
  fun l h => mem l (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ h)))))

private theorem memRegime {V : List Loc} (mem : ∀ l ∈ vectorReads, l ∈ V) :
    ∀ l ∈ regimeReads, l ∈ V :=
  fun l h => memEnable mem l (List.mem_append_left _ (List.mem_append_left _ h))

private theorem memPstate {V : List Loc} (mem : ∀ l ∈ vectorReads, l ∈ V) :
    ∀ l ∈ Mem.CallFootprintCore.allPStateLocs, l ∈ V :=
  fun l h => memEnable mem l (List.mem_append_left _ (List.mem_append_right _ h))

private theorem memZ {V : List Loc} (mem : ∀ l ∈ vectorReads, l ∈ V) (i : Fin 32) :
    Loc.z i ∈ V :=
  mem _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩))))

private theorem memP {V : List Loc} (mem : ∀ l ∈ vectorReads, l ∈ V) (i : Fin 16) :
    Loc.p i ∈ V :=
  mem _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))

private theorem memFfr {V : List Loc} (mem : ∀ l ∈ vectorReads, l ∈ V) :
    Loc.field .«_FFR» ∈ V :=
  mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (by decide)))))

public theorem reset {V : List Loc} (mem : ∀ l ∈ vectorReads, l ∈ V) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs (ResetSVEState ())
        :=
  resetSVEState_agreement (memZ mem) (memP mem) (memFfr mem) (fun v =>
    writeSingle (.field .FPSR) Register.FPSR v (fieldWhole .FPSR) (fun _ _ => rfl))

public theorem gprUpper {V : List Loc} (mem : ∀ l ∈ vectorReads, l ∈ V)
    (modeQuery : IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs
     (UsingAArch32 ())) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs
      (AArch64_MaybeZeroRegisterUppers ()) :=
  maybeZeroGprUppers_agreement (fun i => mem _
                                (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))
    (memPstate mem) modeQuery (IsaWitness.Std.UserView.elUsingAny_agreement (memRegime mem))
    (IsaWitness.Std.UserView.el2Enabled_agreement (memRegime mem))

public theorem sveUpper {V : List Loc} (mem : ∀ l ∈ vectorReads, l ∈ V) (el : BitVec 2) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs
        (MaybeZeroSVEUppers el) :=
      by
  have streamMem : ∀ l ∈ IsaWitness.Std.UserView.lengthReads, l ∈ V :=
    memLength mem
  have za : Loc.field .«_ZA» ∈ V :=
    mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (by decide)))))
  have f := memRegime mem (.field .FeatureImpl) (by decide)
  have h := memRegime mem (.bBitVec_64 .HCR_EL2) (by decide)
  have maxSvl : Loc.bInt .«__max_implemented_smeveclen» ∈ V :=
    streamMem _ IsaWitness.Std.UserView.ExceptionLengthAgreement.maxSvl_in_reads
  exact maybeZeroSVEUppers_agreement (memPstate mem) f h (memZ mem) (memP mem) (memFfr mem) za
    (IsaWitness.Std.UserView.currentVl_agreement (memLength mem))
    (IsaWitness.Std.UserView.ExceptionLengthAgreement.streamingLength streamMem)
    (IsaWitness.Std.UserView.ExceptionLengthAgreement.maxStreamingLength maxSvl)
    (IsaWitness.Std.UserView.fpEnabled_agreement (memEnable mem))
    (IsaWitness.Std.UserView.sveEnabled_agreement (memEnable mem))
    (IsaWitness.Std.UserView.elUsingAny_agreement (memRegime mem))
    (IsaWitness.Std.UserView.el2Enabled_agreement (memRegime mem)) el


end
end IsaWitness.Std.UserView.ExceptionVectorAgreement
