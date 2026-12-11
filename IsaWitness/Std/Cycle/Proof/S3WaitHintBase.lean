/-
af2 (pipeline lane, H1), fresh tree. Base of the `Is`-generalized WFE / WFI walk: the error-branch lift
`runOK2_is_mono` and the `ExecW` wait steps (`WaitForEvent`, `WaitForInterrupt`, `EventRegister := 0`) used by the
terminal (`Pt`-shape) instances. The walk's own helpers and the `wfe*P` / `wfi*P` programs are S3WaitHint's
(`import all`). Landing: fold into S3WaitHint itself.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3WaitHint
public import IsaWitness.Std.Cycle.Proof.S3UserSysReg
import all IsaWitness.Std.Cycle.Proof.S3WaitHint
import all IsaWitness.Std.Cycle.Proof.S3TimedWaitCall
import all IsaWitness.Std.Cycle.Proof.S3TimedWaitCall.Core
import all IsaWitness.Std.Cycle.Proof.S3UserSysReg
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Drive

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

public section

private theorem runOK2_is_mono {α : Type} {A B Iw E : IsaWitness.Std.State → Prop} (hAB : ∀ t, A t → B t)
    {r : EStateM.Result (Sail.Error exception) IsaWitness.Std.State α} (h : RunOK2 A Iw E r) : RunOK2 B Iw E r := by
  rcases r with ⟨_, t⟩ | ⟨e, t⟩
  · exact hAB t h
  · cases e <;> exact h

private theorem execW_waitWrite {sX v : IsaWitness.Std.State} (l : Loc) (f : Regs → Regs)
    (hfr : Footprint.Frames [l] f)
    (hReady : ∀ k ∈ readyLocs, ∀ m ∈ ([l] : Footprint), UserView.LocAlg.overlap k m = false)
    (hExec : ∀ k ∈ execFrameLocs, ∀ m ∈ ([l] : Footprint), UserView.LocAlg.overlap k m = false)
    (hKmc : ∀ k ∈ kmcLocs, ∀ m ∈ ([l] : Footprint), UserView.LocAlg.overlap k m = false)
    (hTrans : ∀ k ∈ ArchFacts.translationControlLocs, ∀ m ∈ ([l] : Footprint),
      UserView.LocAlg.overlap k m = false)
    (hIt : ∀ m ∈ ([l] : Footprint), UserView.LocAlg.overlap (.field .ShouldAdvanceIT) m = false)
    (h : ExecW sX v) : ExecW sX { v with regs := f v.regs } :=
  execW_of_frames l f hfr hReady hExec hKmc hTrans hIt h

private theorem waitForEvent_execW {sX u : IsaWitness.Std.State} (hI : ExecW sX u) (timeout : Int) :
    ∃ t, WaitForEvent timeout u = .ok () t ∧ ExecW sX t := by
  obtain ⟨poll, hPoll⟩ : ∃ b, LocalTimeoutEvent timeout u = .ok b (bumpState 8 u) := ⟨_, rfl⟩
  have hStep : ∀ (v : IsaWitness.Std.State), ExecW sX v →
      ExecW sX
        { { v with regs := Register.IsWFEsleep.set true v.regs } with
          regs := Register._DormantCtlReg.set
            (Sail.BitVec.updateSubrange (Register._DormantCtlReg.get (Register.IsWFEsleep.set true v.regs)) 10 10 1#1)
            (Register.IsWFEsleep.set true v.regs) } := fun v hv =>
    execW_waitWrite _ _ (frames_dormant (fun x => Sail.BitVec.updateSubrange x 10 10 1#1))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (execW_waitWrite _ _ (frames_isWFEsleep true)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hv)
  cases hEv : (Register.EventRegister.get u.regs == 1#1) <;>
    cases hFt : featureAt u.regs .FEAT_WFxT <;> cases poll <;>
    simp only [WaitForEvent, IsEventRegisterSet, HaveFeatWFxT, feature_run, hEv, hFt, hPoll,
      PreSail.readReg_apply, PreSail.writeReg_apply, Bind.bind, EStateM.bind, pure, EStateM.pure,
      Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, EnterLowPowerState]
  all_goals refine ⟨_, rfl, ?_⟩
  all_goals first
    | exact hI
    | exact execW_same (s := u) rfl rfl rfl hI
    | exact hStep u hI
    | exact hStep (bumpState 8 u) (execW_same (s := u) rfl rfl rfl hI)

private theorem waitForInterrupt_execW {sX u : IsaWitness.Std.State} (hI : ExecW sX u) (timeout : Int) :
    ∃ t, WaitForInterrupt timeout u = .ok () t ∧ ExecW sX t := by
  obtain ⟨poll, hPoll⟩ : ∃ b, LocalTimeoutEvent timeout u = .ok b (bumpState 8 u) := ⟨_, rfl⟩
  have hStep : ∀ (v : IsaWitness.Std.State), ExecW sX v →
      ExecW sX
        { { v with regs := Register.IsWFIsleep.set true v.regs } with
          regs := Register._DormantCtlReg.set
            (Sail.BitVec.updateSubrange (Register._DormantCtlReg.get (Register.IsWFIsleep.set true v.regs)) 0 0 1#1)
            (Register.IsWFIsleep.set true v.regs) } := fun v hv =>
    execW_waitWrite _ _ (frames_dormant (fun x => Sail.BitVec.updateSubrange x 0 0 1#1))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (execW_waitWrite _ _ (frames_isWFIsleep true)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hv)
  cases hFt : featureAt u.regs .FEAT_WFxT <;> cases poll <;>
    simp only [WaitForInterrupt, HaveFeatWFxT, feature_run, hFt, hPoll,
      PreSail.readReg_apply, PreSail.writeReg_apply, Bind.bind, EStateM.bind, pure, EStateM.pure,
      Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, EnterLowPowerState]
  all_goals refine ⟨_, rfl, ?_⟩
  all_goals first
    | exact hI
    | exact execW_same (s := u) rfl rfl rfl hI
    | exact hStep u hI
    | exact hStep (bumpState 8 u) (execW_same (s := u) rfl rfl rfl hI)

private theorem execW_clearEvent {sX t : IsaWitness.Std.State} (h : ExecW sX t) :
    ExecW sX { t with regs := Register.EventRegister.set 0#1 t.regs } :=
  execW_waitWrite _ _ (frames_eventReg 0#1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h

end

end IsaWitness.Std.Cycle.Proof
