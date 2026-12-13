/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.BtiEffects
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.BtiEffects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases.Defs
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SysTable
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SysTableCore
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SysTableCore.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.CallFootprintCore
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.RmwFrame
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Core.Tools.Pilot.DemandedProjection
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.ExceptLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.FiniteControl
public import IsaWitness.ModelIface.Core.Tools.Pilot.InvariantLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.Log
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopFrame
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Copy
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm.Field
import IsaWitness.ModelIface.Step.Agreement.Internal.ConcreteMemoryDataScope
import IsaWitness.ModelIface.Step.Agreement.Internal.ConcreteMemoryDescriptorAgreement
import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemAgreement
import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemInstrScope
import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadScope
import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteScope
import IsaWitness.ModelIface.Step.Agreement.Internal.ConcreteTranslationScope
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.A64EL0
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ProgramBtt
import IsaWitness.ModelIface.Step.Agreement.Internal.ExceptionAbortAgreement
import IsaWitness.ModelIface.Step.Agreement.Internal.ExceptionAdapterAgreement
import IsaWitness.ModelIface.Step.Agreement.Internal.ExceptionBrbeAgreement
import IsaWitness.ModelIface.Step.Agreement.Internal.ExceptionDebugAgreement
import IsaWitness.ModelIface.Step.Agreement.Internal.ExceptionEntryAgreement
import IsaWitness.ModelIface.Step.Agreement.Internal.ExceptionSErrorAgreement
import IsaWitness.ModelIface.Step.Agreement.Internal.RegimeAgreement
import IsaWitness.ModelIface.Step.Agreement.Internal.SequentialAgreement
import IsaWitness.ModelIface.Step.Agreement.Internal.VectorLengthAgreement
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemInstrAgreement
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadAgreement
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteAgreement
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.A64EL0
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.MsrWrapper
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ProgramBtt
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.SystemInstrBtt
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.SystemInstrNoSee
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.SystemReadBtt
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.SystemReadNoSee
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.SystemWriteNoSee
public import IsaWitness.ModelIface.Step.Agreement.Internal.SequentialAgreement
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.System IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Kit.Core.ObservationFrame
namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 22000

/-- Tagging the decoded form preserves the system classifier's result on the EL0 controls and
    exception. -/
private theorem systemControls_atSee {reads : List Loc} {action : SailM Unit}
    (uses : ActionRequires reads action)
    (independent : ∀ l ∈ reads, overlap l (.bInt .SEE) = false)
    (see : Int) (s : State) (checked : A64EL0OK (action s) ∧ NoSee (action s)) :
    let t := { s with regs := Register.SEE.set see s.regs }
    A64EL0OK (action t) ∧ NoSee (action t) := by
  let t : State := { s with regs := Register.SEE.set see s.regs }
  let view := Loc.pstate .EL :: Loc.pstate .nRW :: Loc.field .Branchtypetaken :: reads
  have agree : Agree view s.regs t.regs := by
    intro l hl
    apply agreeAt_symm
    apply frames_unchanged (BtiStep.see_frames see)
    intro k hk
    have eq : k = .bInt .SEE := List.mem_singleton.mp hk
    subst k
    simp only [view, List.mem_cons] at hl
    rcases hl with rfl | rfl | rfl | hl
    all_goals first | rfl | exact independent l hl
  have related := (actionRequires_run uses (V := view) (fun _ h => by simp [view, h]))
    s t agree (show SameNonRegs s t from rfl)
  have controls {a b : State} (h : Agree view a.regs b.regs) :
      a.regs.PSTATE.EL = b.regs.PSTATE.EL ∧ a.regs.PSTATE.nRW = b.regs.PSTATE.nRW ∧
      a.regs.Branchtypetaken = b.regs.Branchtypetaken := by
    exact ⟨copy_pstateEL (h (.pstate .EL) (by simp [view])),
      copy_pstateNrw (h (.pstate .nRW) (by simp [view])),
      copy_btt (h (.field .Branchtypetaken) (by simp [view]))⟩
  change A64EL0OK (action t) ∧ NoSee (action t)
  cases hs : action s <;> cases ht : action t <;> rw [hs, ht] at related <;> simp only [ResRel] at
      related
  · obtain ⟨el, nrw, btt⟩ := controls related.2.1
    simpa only [hs, A64EL0OK, AtEL0, BttNotReset, NoSee, el, nrw, btt] using checked
  · rename_i err u otherErr v
    obtain ⟨rfl, regs, _⟩ := related
    obtain ⟨el, nrw, btt⟩ := controls regs
    rw [hs] at checked
    cases err <;> simpa only [A64EL0OK, AtEL0, BttNotReset, NoSee, el, nrw, btt] using checked

private theorem independent_of_all (ls : List Loc)
    (proof : ls.all (fun l => overlap l (.bInt .SEE) == false) = true) :
    ∀ l ∈ ls, overlap l (.bInt .SEE) = false :=
  fun l hl => beq_iff_eq.mp (List.all_eq_true.mp proof l hl)

private theorem systemReadsIndependent (direct : List Loc)
    (free : direct.all (fun l => overlap l (.bInt .SEE) == false) = true) :
    ∀ l ∈ ConcreteSystemAgreement.reads direct, overlap l (.bInt .SEE) = false := by
  apply independent_of_all
  simp only [ConcreteSystemAgreement.reads, List.all_append, free, Bool.and_true]
  decide

theorem mrs_btt_of_checked {real : Type} [SailReal real] (x : Mrs.Fields) (s : State)
    (ready : UserReady Mrs.form s) (step : StepReady s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Mrs.form.seeIndex s.regs})
    (access : let t := {s with regs := Register.SEE.set Mrs.form.seeIndex s.regs}
      Mrs.access x t = .ok () t)
    (checked : A64EL0OK
     (AArch64_SysRegRead (2 + x.o0.toNat : Nat) x.op1.toNat x.crn.toNat x.crm.toNat x.op2.toNat
      x.rt.toNat s) ∧ NoSee (AArch64_SysRegRead (2 + x.o0.toNat : Nat) x.op1.toNat x.crn.toNat
          x.crm.toNat x.op2.toNat x.rt.toNat s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Mrs.encode x)) s := by
  let t : State := {s with regs := Register.SEE.set Mrs.form.seeIndex s.regs}
  have accessAt : Mrs.access x t = .ok () t := access
  refine btt_of_decodedProgram (form := Mrs.form) (encode := Mrs.encode)
    (body := fun y => Mrs.access y >>= fun _ => Mrs.execute y) (sites := [])
    x s ready step (Mrs.decode_eq real x s.regs._PC.toNat s ready)
    taken ?_
  change A64EL0OK (EStateM.bind (Mrs.access x) (fun _ => Mrs.execute x) t) ∧
    NoSee (EStateM.bind (Mrs.access x) (fun _ => Mrs.execute x) t)
  simp only [EStateM.bind, accessAt]
  exact systemControls_atSee
      (ConcreteSystemRead.runAgreement (2 + x.o0.toNat : Nat) x.op1.toNat x.crn.toNat x.crm.toNat
       x.op2.toNat x.rt.toNat)
    (systemReadsIndependent _ (by decide)) Mrs.form.seeIndex s checked


theorem msr_btt_of_checked {real : Type} [SailReal real] (x : Msr.Fields) (s : State)
    (ready : UserReady Msr.form s) (step : StepReady s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Msr.form.seeIndex s.regs})
    (access : let t := {s with regs := Register.SEE.set Msr.form.seeIndex s.regs}
      Msr.access x t = .ok () t)
    (checked : NoSee
     (AArch64_SysRegWrite (2 + x.o0.toNat : Nat) x.op1.toNat x.crn.toNat x.crm.toNat x.op2.toNat
      x.rt.toNat s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Msr.encode x)) s := by
  let t : State := {s with regs := Register.SEE.set Msr.form.seeIndex s.regs}
  have accessAt : Msr.access x t = .ok () t := access
  refine btt_of_decodedProgram (form := Msr.form) (encode := Msr.encode)
    (body := fun y => Msr.access y >>= fun _ => Msr.execute y) (sites := [])
    x s ready step (Msr.decode_eq real x s.regs._PC.toNat s ready)
    taken ?_
  change A64EL0OK (EStateM.bind (Msr.access x) (fun _ => Msr.execute x) t) ∧
    NoSee (EStateM.bind (Msr.access x) (fun _ => Msr.execute x) t)
  simp only [EStateM.bind, accessAt]
  exact systemControls_atSee
      (ConcreteSystemWrite.runAgreement (2 + x.o0.toNat : Nat) x.op1.toNat x.crn.toNat x.crm.toNat
       x.op2.toNat x.rt.toNat)
    (systemReadsIndependent _ (by decide)) Msr.form.seeIndex s
        ⟨KAAuto.ArmFull.Functions.AArch64_SysRegWrite _ _ _ _ _ _ s (atEL0_of_stepReady step) step.user.aarch64, checked⟩


theorem sys_btt_of_checked {real : Type} [SailReal real] (x : Sys.Fields) (s : State)
    (ready : UserReady Sys.form s) (step : StepReady s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Sys.form.seeIndex s.regs})
    (access : let t := {s with regs := Register.SEE.set Sys.form.seeIndex s.regs}
      Sys.access x t = .ok () t)
    (checked : A64EL0OK
     (AArch64_SysInstr 1 x.op1.toNat x.crn.toNat x.crm.toNat x.op2.toNat x.rt.toNat s) ∧ NoSee
         (AArch64_SysInstr 1 x.op1.toNat x.crn.toNat x.crm.toNat x.op2.toNat x.rt.toNat s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Sys.encode x)) s := by
  let t : State := {s with regs := Register.SEE.set Sys.form.seeIndex s.regs}
  have accessAt : Sys.access x t = .ok () t := access
  refine btt_of_decodedProgram (form := Sys.form) (encode := Sys.encode)
    (body := fun y => Sys.access y >>= fun _ => Sys.execute y) (sites := [])
    x s ready step (Sys.decode_eq real x s.regs._PC.toNat s (BtiStep.ready_see Sys.form s ready))
    taken ?_
  change A64EL0OK (EStateM.bind (Sys.access x) (fun _ => Sys.execute x) t) ∧
    NoSee (EStateM.bind (Sys.access x) (fun _ => Sys.execute x) t)
  simp only [EStateM.bind, accessAt]
  exact systemControls_atSee
      (ConcreteSystemInstr.runAgreement 1 x.op1.toNat x.crn.toNat x.crm.toNat x.op2.toNat
       x.rt.toNat)
    (systemReadsIndependent _ (by decide)) Sys.form.seeIndex s checked


/-- The decoder's SEE tag is invisible to this system action's classified inputs.
The relational interpreter carries both the exception tag and the final branch field. -/
theorem systemResult_atSee {reads : List Loc} {action : SailM Unit}
    (uses : ActionRequires reads action)
    (independent : ∀ l ∈ reads, overlap l (.bInt .SEE) = false)
    (see : Int) (s : State) (clean : NoSee (action s))
    (kept : BttNotReset (stateOf (action s)).regs) :
    let t := { s with regs := Register.SEE.set see s.regs }
    NoSee (action t) ∧ BttNotReset (stateOf (action t)).regs := by
  let t : State := { s with regs := Register.SEE.set see s.regs }
  let view := Loc.field .Branchtypetaken :: reads
  have agree : Agree view s.regs t.regs := by
    intro l inView
    apply agreeAt_symm
    apply frames_unchanged (BtiStep.see_frames see)
    intro k hk
    have eq : k = .bInt .SEE := List.mem_singleton.mp hk
    subst k
    rcases List.mem_cons.mp inView with rfl | h
    · rfl
    · exact independent l h
  have related := (actionRequires_run uses (V := view) (fun _ h => List.mem_cons_of_mem _ h))
    s t agree (show SameNonRegs s t from rfl)
  have transfer {u v : State} (a : Agree view u.regs v.regs) (h : BttNotReset u.regs) :
      BttNotReset v.regs := by
    have br := a (.field .Branchtypetaken) List.mem_cons_self
    have eq := congrArg (fun r : Regs => r.Branchtypetaken) br
    change u.regs.Branchtypetaken = v.regs.Branchtypetaken at eq
    change v.regs.Branchtypetaken ≠ _
    rwa [← eq]
  change NoSee (action t) ∧ BttNotReset (stateOf (action t)).regs
  have transferError (e : Sail.Error exception) (u v : State)
      (noRetry : NoSee (α := Unit) (.error e u)) : NoSee (α := Unit) (.error e v) := by
    cases e <;> exact noRetry
  cases h : action s <;> cases k : action t <;> rw [h, k] at related <;>
    simp only [ResRel] at related
  · rw [h] at kept
    exact ⟨trivial, transfer related.2.1 kept⟩
  · rw [h] at kept clean
    obtain ⟨rfl, regs, _⟩ := related
    exact ⟨transferError _ _ _ clean, transfer regs kept⟩

/-- Branch-state preservation for the ordinary system execution and the taken BTI edge. -/
theorem btt_of_classifiedSystemDispatch {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {body : F → SailM Unit} {sites : List Nat}
    (x : F) (s : State) (ready : UserReady form s) (step : StepReady s)
    (dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => body x)
        (BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}))
    (ordinary : let after := BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}
      NoSee (body x after) ∧ BttNotReset (stateOf (body x after)).regs) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}
  rcases decodeA64_bti_outcome_at x s ready dispatch with ⟨_, out⟩ | ⟨bti, fault, out⟩
  · have clean : NoSee ((__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s) :=
      out.symm ▸ ordinary.1
    intro _
    rw [decodeExecute_eq_of_noSee (encode x) s step.off clean, out]
    exact ordinary.2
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

theorem sys_btt {real : Type} [SailReal real] (x : Sys.Fields) (s : State)
    (ready : UserReady Sys.form s) (step : StepReady s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Sys.form.seeIndex s.regs})
    (access : let t := {s with regs := Register.SEE.set Sys.form.seeIndex s.regs}
      Sys.access x t = .ok () t) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Sys.encode x)) s := by
  let t : State := {s with regs := Register.SEE.set Sys.form.seeIndex s.regs}
  have accessAt : Sys.access x t = .ok () t := access
  refine btt_of_classifiedSystemDispatch (form := Sys.form) (encode := Sys.encode)
    (body := fun y => Sys.access y >>= fun _ => Sys.execute y) (sites := [])
    x s ready step (Sys.decode_eq real x s.regs._PC.toNat s (BtiStep.ready_see Sys.form s ready))
    taken ?_
  change NoSee (EStateM.bind (Sys.access x) (fun _ => Sys.execute x) t) ∧
    BttNotReset (stateOf (EStateM.bind (Sys.access x) (fun _ => Sys.execute x) t)).regs
  simp only [EStateM.bind, accessAt]
  apply systemResult_atSee
      (ConcreteSystemInstr.runAgreement 1 x.op1.toNat x.crn.toNat x.crm.toNat x.op2.toNat
       x.rt.toNat)
    (systemReadsIndependent _ (by decide)) Sys.form.seeIndex s
  · exact sysInstr_noSee _ _ _ _ _ _ s
  · exact Btt.toKeeps (Btt.BttAuto.ArmFull.Functions.AArch64_SysInstr _ _ _ _ _ _) s
      (atEL0_of_stepReady step).2


theorem mrs_btt {real : Type} [SailReal real] (x : Mrs.Fields) (s : State)
    (ready : UserReady Mrs.form s) (step : StepReady s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Mrs.form.seeIndex s.regs})
    (access : let t := {s with regs := Register.SEE.set Mrs.form.seeIndex s.regs}
      Mrs.access x t = .ok () t) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Mrs.encode x)) s := by
  let t : State := {s with regs := Register.SEE.set Mrs.form.seeIndex s.regs}
  have accessAt : Mrs.access x t = .ok () t := access
  refine btt_of_classifiedSystemDispatch (form := Mrs.form) (encode := Mrs.encode)
    (body := fun y => Mrs.access y >>= fun _ => Mrs.execute y) (sites := [])
    x s ready step (Mrs.decode_eq real x s.regs._PC.toNat s ready)
    taken ?_
  change NoSee (EStateM.bind (Mrs.access x) (fun _ => Mrs.execute x) t) ∧
    BttNotReset (stateOf (EStateM.bind (Mrs.access x) (fun _ => Mrs.execute x) t)).regs
  simp only [EStateM.bind, accessAt]
  apply systemResult_atSee
      (ConcreteSystemRead.runAgreement (2 + x.o0.toNat : Nat) x.op1.toNat x.crn.toNat x.crm.toNat
       x.op2.toNat x.rt.toNat)
    (systemReadsIndependent _ (by decide)) Mrs.form.seeIndex s
  · exact sysRegRead_noSee _ _ _ _ _ _ s
  · exact Btt.toKeeps (Btt.BttAuto.ArmFull.Functions.AArch64_SysRegRead _ _ _ _ _ _) s
      (atEL0_of_stepReady step).2



theorem msr_btt {real : Type} [SailReal real] (x : Msr.Fields) (s : State)
    (ready : UserReady Msr.form s) (step : StepReady s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Msr.form.seeIndex s.regs})
    (access : let t := {s with regs := Register.SEE.set Msr.form.seeIndex s.regs}
      Msr.access x t = .ok () t) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Msr.encode x)) s :=
  msr_btt_of_checked x s ready step taken access (sysRegWrite_noSee _ _ _ _ _ _ s)


end IsaWitness.Std.UserView.Decode
end
