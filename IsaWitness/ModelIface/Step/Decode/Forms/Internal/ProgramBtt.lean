/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.SeeRetry
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BtiNoME
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Step.Kit.GuardedBtiStep
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.SimdShiftRetry
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Copy
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm.Field
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
import IsaWitness.ModelIface.Step.Kit.GuardedBtiStep
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.A64EL0
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! Architectural EL0 controls through compiled execute programs and the actual decoder. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.UserView.LocAlg

namespace IsaWitness.Std.UserView.Decode

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

private def DecoderLiveness {α : Type} (action : SailM α) : Prop :=
  ∀ s, AtEL0 s → s.regs.PSTATE.nRW = 0#1 → A64EL0OK (action s) ∧ NoSee (action s)

theorem copy_pstateEL {u v : Regs} (h : AgreeAt (.pstate .EL) u v) :
    u.PSTATE.EL = v.PSTATE.EL := by
  unfold AgreeAt at h
  have same := congrArg (fun r : Regs => r.PSTATE.EL) h
  change u.PSTATE.EL = v.PSTATE.EL at same
  exact same

theorem copy_pstateNrw {u v : Regs} (h : AgreeAt (.pstate .nRW) u v) :
    u.PSTATE.nRW = v.PSTATE.nRW := by
  unfold AgreeAt at h
  have same := congrArg (fun r : Regs => r.PSTATE.nRW) h
  change u.PSTATE.nRW = v.PSTATE.nRW at same
  exact same

theorem copy_btt {u v : Regs} (h : AgreeAt (.field .Branchtypetaken) u v) :
    u.Branchtypetaken = v.Branchtypetaken := by
  unfold AgreeAt at h
  have same := congrArg (fun r : Regs => r.Branchtypetaken) h
  change u.Branchtypetaken = v.Branchtypetaken at same
  exact same

/-- Certificate for the three architectural locations used by EL0 preservation. -/
def PreservesDecodeControls (locations : List Loc) : Prop :=
  ∀ l ∈ locations, overlap (.pstate .EL) l = false ∧
    overlap (.pstate .nRW) l = false ∧ overlap (.field .Branchtypetaken) l = false

private theorem frameControls {g : Regs → Regs} {fp : List Loc} (frame : Footprint.Frames fp g)
    (scope : PreservesDecodeControls fp) (r : Regs) :
    (g r).PSTATE.EL = r.PSTATE.EL ∧ (g r).PSTATE.nRW = r.PSTATE.nRW ∧
      (g r).Branchtypetaken = r.Branchtypetaken :=
  ⟨copy_pstateEL (frames_unchanged frame (fun l h => (scope l h).1) r),
    copy_pstateNrw (frames_unchanged frame (fun l h => (scope l h).2.1) r),
    copy_btt (frames_unchanged frame (fun l h => (scope l h).2.2) r)⟩

/-- Program-side conditions independent of live data. The call contract can be discharged
by source lemmas for the particular selector or by the model's dedicated interface. -/
inductive DecoderProgram : Prog → Prop where
  | done : DecoderProgram .done
  | setRegs {g fp fr k} : PreservesDecodeControls fp →
      DecoderProgram k → DecoderProgram (.setRegs g fp fr k)
  | bump {site k} : DecoderProgram k → DecoderProgram (.bump site k)
  | skip {sites k} : DecoderProgram k → DecoderProgram (.skip sites k)
  | peek {α} {getter : Regs → α} {k} : (∀ v, DecoderProgram (k v)) →
      DecoderProgram (.peek getter k)
  | choose {α site} {u : Undef α} {k} : u.Safe →
      (∀ v, DecoderProgram (k v)) → DecoderProgram (.choose site u k)
  | test {test yes no} : DecoderProgram yes → DecoderProgram no →
      DecoderProgram (.test test yes no)
  | call {α} {call : State → Call α} {k} :
      (∀ s, AtEL0 s → s.regs.PSTATE.nRW = 0#1 →
        A64EL0OK ((call s).run s) ∧ NoSee ((call s).run s)) →
      (∀ v, DecoderProgram (k v)) → DecoderProgram (.call call k)
  | raise {error} : (∀ s, IsSEE (error s) = false) → DecoderProgram (.raise error)

theorem DecoderProgram.run {p : Prog} (closed : DecoderProgram p) :
    DecoderLiveness p.run := by
  induction closed with
  | done => exact fun _ h0 h64 => ⟨⟨h0, h64⟩, trivial⟩
  | @setRegs g fp frame k scope _ ih =>
    intro s h0 h64
    rw [Prog.run_setRegs]
    obtain ⟨el, nrw, branch⟩ := frameControls (frame s) scope s.regs
    have kept := h0.2
    change s.regs.Branchtypetaken ≠ .BranchType_RESET at kept
    exact ih _ ⟨el.trans h0.1, fun reset => kept (branch.symm.trans reset)⟩ (nrw.trans h64)
  | bump _ ih =>
    intro s h0 h64
    rw [Prog.run_bump]
    exact ih _ h0 h64
  | @skip sites k _ ih =>
    intro s h0 h64
    rw [Prog.run_skip]
    have same := skipState_regs (sites s.regs) s
    exact ih _ ⟨same.symm ▸ h0.1, same.symm ▸ h0.2⟩ (same.symm ▸ h64)
  | peek _ ih =>
    intro s h0 h64
    rw [Prog.run_peek]
    exact ih _ s h0 h64
  | @choose α site u k safe _ ih =>
    intro s h0 h64
    obtain ⟨v, took⟩ := undef_pure u safe (nextLabel site s) (bumpState site s)
    rw [Prog.run_choose, took]
    exact ih v _ h0 h64
  | test _ _ ihYes ihNo =>
    intro s h0 h64
    rw [Prog.run_test]
    split
    · exact ihYes s h0 h64
    · exact ihNo s h0 h64
  | @call α call k closed _ ih =>
    intro s h0 h64
    rw [Prog.run_call]
    obtain ⟨frame, clean⟩ := closed s h0 h64
    cases runCall : (call s).run s with
    | ok v t =>
      rw [runCall] at frame
      simp only [EStateM.bind, runCall]
      exact ih v t frame.1 frame.2
    | error e t =>
      rw [runCall] at frame clean
      simp only [EStateM.bind, runCall]
      cases e <;> exact ⟨frame, clean⟩
  | raise accepted =>
    intro s h0 h64
    rw [Prog.run_raise]
    exact ⟨⟨.inl h0.1, h0.2⟩, accepted s⟩

private theorem btt_of_decoderProgram_eq {real : Type} [SailReal real]
    (word : BitVec 32) (s : State) (ready : StepReady s) (p : Prog)
    (same : (__DecodeA64 (real := real) s.regs._PC.toNat word : SailM Unit) s = p.run s)
    (closed : DecoderProgram p) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 word) s := by
  obtain ⟨kept, clean⟩ := closed.run s (atEL0_of_stepReady ready) ready.user.aarch64
  have safe : NoSee ((__DecodeA64 (real := real) s.regs._PC.toNat word : SailM Unit) s) :=
    same.symm ▸ clean
  apply keepsBtt_of_a64EL0OK
  rw [decodeExecute_eq_of_noSee word s ready.off safe, same]
  exact kept


/-- The proof applies at the actual post-SEE state of the decoder. On the BTI
arm the registered exception result supplies the no-retry outcome. -/
theorem btt_of_decodedProgram {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {body : F → SailM Unit} {sites : List Nat}
    (x : F) (s : State) (ready : UserReady form s) (step : StepReady s)
    (dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => body x)
        (BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}))
    (ordinary : let after := BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}
      A64EL0OK (body x after) ∧ NoSee (body x after)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}
  rcases decodeA64_bti_outcome_at x s ready dispatch with ⟨_, out⟩ | ⟨bti, fault, out⟩
  · have clean : NoSee ((__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s) :=
      out.symm ▸ ordinary.2
    apply keepsBtt_of_a64EL0OK
    rw [decodeExecute_eq_of_noSee (encode x) s step.off clean, out]
    exact ordinary.1
  · obtain ⟨e, t, entered, noRetry⟩ := (takenBtiEdge_iff after).1 taken bti fault
    have h0 : AtEL0 after := by
      obtain ⟨el, branch⟩ := atEL0_of_stepReady step
      unfold AtEL0
      dsimp only [after]
      rw [BtiStep.bumpsState_regs]
      exact ⟨el, branch⟩
    have h64 : after.regs.PSTATE.nRW = 0#1 := by
      dsimp only [after]
      rw [BtiStep.bumpsState_regs]
      exact step.user.aarch64
    have preserved := KAAuto.ArmFull.Functions.AArch64_BranchTargetException (pcBits after) after h0
        h64
    rw [entered] at preserved
    have raw : (__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s =
        .error (.User e) t := by rw [out, EStateM.bind, entered]
    have clean : NoSee ((__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s) :=
        by
      rw [raw]
      exact noRetry
    apply keepsBtt_of_a64EL0OK
    rw [decodeExecute_eq_of_noSee (encode x) s step.off clean, raw]
    exact preserved

theorem scalarProgram_btt {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {body : F → SailM Unit} {sites : List Nat} {exec : BtiStep.ExecSpec F}
    (dispatch : BtiStep.DecodeEq encode body form.seeIndex sites)
    (bodyEq : BtiStep.ExecEq body exec) (x : F) (closed : DecoderProgram (exec.prog x))
    (s : State) (ready : UserReady form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine btt_of_decodedProgram x s ready step
    (dispatch real x s.regs._PC.toNat s (BtiStep.ready_see form s ready)) taken ?_
  let after := BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}
  have stable : after.regs = Register.SEE.set form.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have el0 : after.regs.PSTATE.EL = 0#2 := by rw [stable]; exact ready.el0
  have branch : BttNotReset after.regs := by rw [stable]; exact (atEL0_of_stepReady step).2
  have nrw : after.regs.PSTATE.nRW = 0#1 := by rw [stable]; exact ready.aarch64
  change A64EL0OK (body x after) ∧ NoSee (body x after)
  rw [bodyEq x after el0]
  exact closed.run after ⟨el0, branch⟩ nrw


/-- Static architectural rejection and the BTI route are distinguished before
applying the execute-program preservation proof. -/
theorem guardedScalarProgram_btt {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {body : F → SailM Unit} {reject : F → Bool}
    {sites : List Nat} {exec : BtiStep.ExecSpec F}
    (dispatch : GuardedBtiStep.DecodeEq encode body reject form.seeIndex sites)
    (bodyEq : BtiStep.ExecEq body exec) (x : F) (closed : DecoderProgram (exec.prog x))
    (s : State) (ready : UserReady form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}
  have stable : after.regs = Register.SEE.set form.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have el0 : after.regs.PSTATE.EL = 0#2 := by rw [stable]; exact ready.el0
  have branch : BttNotReset after.regs := by rw [stable]; exact (atEL0_of_stepReady step).2
  have nrw : after.regs.PSTATE.nRW = 0#1 := by rw [stable]; exact ready.aarch64
  have actual := dispatch real x s.regs._PC.toNat s (BtiStep.ready_see form s ready)
  cases rejected : reject x
  · refine btt_of_decodedProgram (body := body) x s ready step ?_ taken ?_
    · simpa only [rejected, Bool.false_eq_true, ↓reduceIte] using actual
    · change A64EL0OK (body x after) ∧ NoSee (body x after)
      rw [bodyEq x after el0]
      exact closed.run after ⟨el0, branch⟩ nrw
  · have raised : (__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s =
        .error (.User (.Error_Undefined ())) after := by
      calc
        _ = (sailThrow (.Error_Undefined ()) : SailM Unit) after := by
          simpa only [rejected, ↓reduceIte] using actual
        _ = _ := rfl
    have clean : NoSee ((__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s) :=
        by
      rw [raised]
      rfl
    apply keepsBtt_of_a64EL0OK
    rw [decodeExecute_eq_of_noSee (encode x) s step.off clean, raised]
    exact ⟨Or.inl el0, branch⟩


end IsaWitness.Std.UserView.Decode
end
