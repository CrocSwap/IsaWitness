/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.PacAuthCore
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Draws

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive IsaWitness.Std.Regime
open IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

private def FramedAuth (P E : State → Prop) (action : SailM (BitVec 64)) (s : State) : Prop :=
  ∃ t, (∃ v, action s = .ok v t ∧ P t) ∨
    (action s = .error (.User (.Error_ExceptionTaken ())) t ∧ E t)

private theorem framedAuth_bind {α : Type} {a : SailM α} {tail : α → SailM (BitVec 64)} {s t :
  State}
    {P E : State → Prop} {v : α} (head : a s = .ok v t) (next : FramedAuth P E (tail v) t) :
    FramedAuth P E (a >>= tail) s := by
  obtain ⟨final, observed⟩ := next
  exact ⟨final, by rw [Regime.bind_okS head]; exact observed⟩

private theorem framedAuth_after {P E W : State → Prop} {action : SailM (BitVec 64)}
    {tail : BitVec 64 → SailM (BitVec 64)} {s : State}
    (head : ∃ value t, action s = .ok value t ∧ W t)
    (next : ∀ value t, W t → FramedAuth P E (tail value) t) : FramedAuth P E (action >>= tail) s :=
      by
  obtain ⟨value, t, observed, state⟩ := head
  exact framedAuth_bind observed (next value t state)

/-- The model authentication body with a supported pointer slice returns a
pointer or executes the literal PAC-failure exception. The position is supplied
by the actual translation query. -/
theorem auth_instr_framed_of_bottom {E : State → Prop} (ptr modifier : BitVec 64) (key : BitVec
  128) (keyNumber : BitVec 1) (s : State)
    (user : Debug.UserCtx s) (bottom : Int) (bottomMin : 1 ≤ bottom) (bottomMax : bottom ≤ 54)
    (noImp : featureAt s.regs .FEAT_PACIMP = false) (qarma3 : featureAt s.regs .FEAT_PACQARMA3 =
      true)
    (enhanced : featureAt s.regs .FEAT_PAuth2 = true) (fpac : featureAt s.regs .FEAT_FPACCOMBINE =
      true)
    (readTbi : ∀ t, t.regs = s.regs → ∃ v u, EffectiveTBI ptr true EL0 t = .ok v u ∧ u.regs =
      s.regs)
    (readMtx : ∀ t, t.regs = s.regs → ∃ u, EffectiveMTX ptr true EL0 t = .ok 0#1 u ∧ u.regs =
      s.regs)
    (readBottom : ∀ t, t.regs = s.regs → ∃ u, CalculateBottomPACBit
      (BitVec.setWidth 1 (BitVec.join1 [BitVec.access ptr 55])) t = .ok bottom u ∧ u.regs = s.regs)
    (fail : ∀ t, Register.RC.set (Register.RC.get s.regs) t.regs = s.regs →
      ∃ out, AArch64_PACFailException ((0#1) +++ keyNumber) t = .error (.User
        (.Error_ExceptionTaken ())) out ∧ E out) :
    ∃ final, (∃ value, Auth ptr modifier key false keyNumber false s = .ok value final ∧
      Register.RC.set (Register.RC.get s.regs) final.regs = s.regs) ∨
      (Auth ptr modifier key false keyNumber false s = .error (.User (.Error_ExceptionTaken ()))
        final ∧ E final) := by
  let P := fun t : State => Register.RC.set (Register.RC.get s.regs) t.regs = s.regs
  change FramedAuth P E (Auth ptr modifier key false keyNumber false) s
  unfold Auth
  obtain ⟨_, draw0⟩ := authDraw 1293 64 s
  refine framedAuth_bind draw0 ?_
  obtain ⟨_, draw1⟩ := authDraw 1294 64 (bumpState 1293 s)
  refine framedAuth_bind draw1 ?_
  obtain ⟨_, draw2⟩ := authDraw 1295 2 (bumpState 1294 (bumpState 1293 s))
  refine framedAuth_bind draw2 ?_
  let initial := bumpState 1295 (bumpState 1294 (bumpState 1293 s))
  have level : readReg Register.PSTATE initial = .ok s.regs.PSTATE initial := rfl
  refine framedAuth_bind level ?_
  obtain ⟨tbi, a, tbiRan, regA⟩ := readTbi initial rfl
  have tbiAt : EffectiveTBI ptr (! false) s.regs.PSTATE.EL initial = .ok tbi a := by
    rw [user.el0]; exact tbiRan
  refine framedAuth_bind tbiAt ?_
  have pstate : readReg Register.PSTATE a = .ok s.regs.PSTATE a := by rw [← regA]; rfl
  refine framedAuth_bind pstate ?_
  obtain ⟨b, mtxRan, regB⟩ := readMtx a regA
  have mtxAt : EffectiveMTX ptr (! false) s.regs.PSTATE.EL a = .ok 0#1 b := by rw [user.el0]; exact
    mtxRan
  refine framedAuth_bind mtxAt ?_
  obtain ⟨c, bottomRan, regC⟩ := readBottom b regB
  refine framedAuth_bind bottomRan ?_
  have compute (original : BitVec 64) : ∃ value t,
      ComputePAC original modifier (Sail.BitVec.extractLsb key 127 64) (Sail.BitVec.extractLsb key
        63 0)
        false c = .ok value t ∧ Register.RC.set (Register.RC.get s.regs) t.regs = s.regs := by
    rw [computePAC_auth_qarma3 _ _ _ _ c (regC.symm ▸ noImp) (regC.symm ▸ qarma3)]
    obtain ⟨value, t, ran⟩ := computePACQARMA3_returns original modifier _ _ c
    have framed := (computePACQARMA3_frame _ _ _ _ value c t ran).1
    rw [regC] at framed
    exact ⟨value, t, ran, framed⟩
  have next {value : BitVec 64} (t : State) (restored : Register.RC.set (Register.RC.get s.regs)
    t.regs = s.regs)
      (failed : Bool) : FramedAuth P E
        ((if failed then AArch64_PACFailException (0#1 +++ keyNumber) else pure ()) >>= fun _ =>
          pure value) t := by
    cases failed
    · exact ⟨t, Or.inl ⟨value, rfl, restored⟩⟩
    · obtain ⟨endState, err, kept⟩ := fail t restored
      exact ⟨endState, Or.inr ⟨by simp only [↓reduceIte, bind, EStateM.bind, err], kept⟩⟩
  have readEnhanced (t : State) (h : Register.RC.set (Register.RC.get s.regs) t.regs = s.regs) :
      HaveEnhancedPAC2 () t = .ok true t := by
    have feat : featureAt t.regs .FEAT_PAuth2 = true :=
      (congrArg (fun r => featureAt r .FEAT_PAuth2) h).trans enhanced
    simp only [HaveEnhancedPAC2, feature_run, feat]
  have readFpac (t : State) (h : Register.RC.set (Register.RC.get s.regs) t.regs = s.regs) :
      HaveFPACCombined () t = .ok true t := by
    have feat : featureAt t.regs .FEAT_FPACCOMBINE = true :=
      (congrArg (fun r => featureAt r .FEAT_FPACCOMBINE) h).trans fpac
    simp only [HaveFPACCombined, feature_run, feat]
  have notTooHigh : (bottom ≥b (55 : Int)) = false := by
    change decide (55 ≤ bottom) = false
    exact decide_eq_false (by omega)
  have bottomRange : ((0 ≤b (bottom - 1)) && ((bottom - 1) <b 64)) = true := by
    change (decide (0 ≤ bottom - 1) && decide (bottom - 1 < 64)) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  have tbiRange : ((0 ≤b ((56 : Int) - bottom - 1)) && (((56 : Int) - bottom - 1) <b 64)) = true :=
    by
    change (decide (0 ≤ 56 - bottom - 1) && decide (56 - bottom - 1 < 64)) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  have wideRange : ((0 ≤b ((64 : Int) - bottom - 1)) && (((64 : Int) - bottom - 1) <b 64)) = true
    := by
    change (decide (0 ≤ 64 - bottom - 1) && decide (64 - bottom - 1 < 64)) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  have patchRange : ((0 ≤b bottom) && (bottom ≤b 54)) = true := by
    change (decide (0 ≤ bottom) && decide (bottom ≤ 54)) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  cases top : (tbi == 1#1)
  all_goals
    simp (config := {decide := true}) only [notTooHigh, bottomRange, tbiRange, wideRange,
      patchRange,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte, ArmFull.assert, PreSail.assert, pure_bind,
        bind_assoc]
  all_goals
    refine framedAuth_after (compute _) fun value t restored => ?_
    refine framedAuth_bind (readEnhanced t restored) ?_
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine framedAuth_bind (readFpac t restored) ?_
    simp only [↓reduceIte, pure_bind]
    exact next t restored _

end IsaWitness.Std.UserView.Decode
end
