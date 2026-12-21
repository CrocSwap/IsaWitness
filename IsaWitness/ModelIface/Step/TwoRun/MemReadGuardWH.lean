/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.MemWriteReadyWH
import IsaWitness.ModelIface.Step.TwoRun.FetchPairHDE
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadData

public import IsaWitness.ModelIface.Step.TwoRun.MemReadAlignedWH
import IsaWitness.Base.Tools.TwoRun

/-! Counter agreement for the alignment guard and device-page choice. -/
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Std.Leak
open IsaWitness.ModelIface.Step.TwoRun IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open IsaWitness.ModelIface.Step.TwoRun.MemReadPairWH
namespace IsaWitness.ModelIface.Step.TwoRun.MemReadPPairWH
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.Step.StepFacts]

open IsaWitness.ModelIface.Step.TwoRun.MemWritePairWH
open IsaWitness.Std.TwoRun (SameObs)

namespace Crossing

open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess

def guardSites (r : Regs) : List Nat := Mem.security0Sites r ++ hostSites r ++ [771]

theorem guardSites_eq {a b : Regs} (hw : WalkRegsEqHDE a b) : guardSites a = guardSites b := by
  have hf : ∀ x, featureAt a x = featureAt b x := fun x => by
    unfold featureAt; rw [hw.1.feat]; rfl
  have hs : Register.SCR_EL3.get a = Register.SCR_EL3.get b :=
    (hw.1.b64 .SCR_EL3 rfl).trans rfl
  unfold guardSites Mem.security0Sites haveEL hostSites el2Sites hasEL3 hasEL2 nonSecure secureEL2
  simp only [hf,hs]

variable {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}

theorem regime_run (i : InScope s va acc c) (h : Controls s) :
    TranslationRegime EL0 s = .ok .Regime_EL20
      (skipState (Mem.security0Sites s.regs ++ hostSites s.regs) s) := by
  have cur : CurrentSecurityState () s = .ok .SS_NonSecure
      (skipState (Mem.security0Sites s.regs) s) := by
    have sec := Mem.securityStateAtEL0_run s i.noA32 (by intro on; rw [h.rme] at on; cases on)
    rw [Mem.security0State_eq s i.noA32] at sec
    have e : CurrentSecurityState () s = SecurityStateAtEL EL0 s := by
      unfold CurrentSecurityState
      simp only [bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE, i.execEL0]
      rfl
    have ss := i.curSS
    rw [runVal, e, sec, i.nonsecure] at ss
    rw [e,sec,Option.some.inj ss]
  let u := skipState (Mem.security0Sites s.regs) s
  have regs : u.regs = s.regs := (frame_skip _ _).1
  have host := isInHost_run u (regs ▸ i.execEL0) (regs ▸ i.noA32) (regs ▸ i.aa64el0)
  have e : IsInHost () u = ELIsInHost EL0 u := by
    unfold IsInHost
    simp only [bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE, regs, i.execEL0]
    rfl
  rw [e,regs] at host
  have raw : TranslationRegime EL0 s =
      .ok (if hostAt s.regs then .Regime_EL20 else .Regime_EL10)
        (skipState (Mem.security0Sites s.regs ++ hostSites s.regs) s) := by
    rw [skipState, List.foldl_append]
    unfold TranslationRegime
    simp only [show (EL0 == EL3) = false by decide, show (EL0 == EL2) = false by decide,
      show (EL0 == EL1) = false by decide, show (EL0 == EL0) = true by decide,
      Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure, cur]
    change EStateM.bind (ELIsInHost EL0) _ u = _
    rw [EStateM.bind,host]
    rfl
  have reg := h.regime
  rw [runVal,raw] at reg
  rw [raw,Option.some.inj reg]

theorem guard_run (i : InScope s va acc c) (h : Controls s) (A : DataLoadAcc acc)
    (ho : (acc.acqsc || acc.acqpc || acc.relsc) = false) (n : Int) :
    AArch64_UnalignedAccessFaults acc va n s = .ok false (skipState (guardSites s.regs) s) := by
  let u := skipState (Mem.security0Sites s.regs ++ hostSites s.regs) s
  have align : AlignmentEnforced () s = .ok false (skipState (guardSites s.regs) s) := by
    have raw : ∃ b, AlignmentEnforced () s = .ok b (bumpState 771 u) := by
      unfold AlignmentEnforced
      rw [bind_okS (show readReg Register.PSTATE s = .ok s.regs.PSTATE s from rfl),
        show s.regs.PSTATE.EL = EL0 from i.execEL0, bind_okS (regime_run i h)]
      exact ⟨_,rfl⟩
    obtain ⟨b,rb⟩ := raw
    have ok := h.mem.noAlignCheck
    rw [runVal,rb] at ok
    rw [rb,Option.some.inj ok,guardSites,skipState,List.foldl_append]
    rfl
  unfold AArch64_UnalignedAccessFaults
  rw [bind_okS align]
  have noGCS : (acc.acctype == AccessType.AccessType_GCS) = false := by
    rcases A.data with k | k <;> rw [k] <;> rfl
  simp only [Bool.false_eq_true, ↓reduceIte, noGCS, A.plain.1, A.plain.2.1, A.plain.2.2,
    i.plain.2.2.2.1, Bool.false_or, ho]
  rfl

theorem guard_occ (hw : WalkRegsEqHDE s.regs t.regs) (occ : s.choiceOcc = t.choiceOcc) :
    (skipState (guardSites s.regs) s).choiceOcc = (skipState (guardSites t.regs) t).choiceOcc := by
  have aux : ∀ (ks : List Nat) (a b : State), a.choiceOcc = b.choiceOcc →
      (skipState ks a).choiceOcc = (skipState ks b).choiceOcc := by
    intro ks; induction ks with
    | nil => intro a b h; exact h
    | cons k ks ih =>
      intro a b h
      exact ih (bumpState k a) (bumpState k b) (by unfold bumpState; simp only [h])
  rw [guardSites_eq hw]
  exact aux _ _ _ occ

theorem dev_pair (occ : s.choiceOcc = t.choiceOcc) (ch : s.choiceState = t.choiceState) :
    ∃ c, ConstrainUnpredictable .Unpredictable_DEVPAGE2 s = .ok c (bumpState 1195 s) ∧
      ConstrainUnpredictable .Unpredictable_DEVPAGE2 t = .ok c (bumpState 1195 t) ∧
      ((c == .Constraint_FAULT) || (c == .Constraint_NONE)) = true ∧
      (bumpState 1195 s).choiceOcc = (bumpState 1195 t).choiceOcc := by
  have e : nextLabel 1195 s = nextLabel 1195 t := by unfold nextLabel; rw [occ]
  have draw : ∃ v, undefined_range_at (nextLabel 1195 s) 0 1 (bumpState 1195 s) =
      .ok v (bumpState 1195 s) ∧ undefined_range_at (nextLabel 1195 t) 0 1 (bumpState 1195 t) =
      .ok v (bumpState 1195 t) := by
    rw [e]
    refine ⟨_, rfl, ?_⟩
    simp only [undefined_range_at, bumpState, ch]
    rfl
  obtain ⟨v, a, b⟩ := draw
  refine ⟨if Sail.Int.toNatChecked v == 0 then .Constraint_FAULT else .Constraint_NONE,
    ?_,?_,by split <;> rfl, by unfold bumpState; simp only [occ]⟩
  · simp only [ConstrainUnpredictable, C47PickDEVPAGE2, bind_assoc, bind_map_left]
    rw [bind_okS (occLabel_run 1195 s), bind_okS a]
    rfl
  · simp only [ConstrainUnpredictable, C47PickDEVPAGE2, bind_assoc, bind_map_left]
    rw [bind_okS (occLabel_run 1195 t), bind_okS b]
    rfl

end Crossing
end IsaWitness.ModelIface.Step.TwoRun.MemReadPPairWH
end
