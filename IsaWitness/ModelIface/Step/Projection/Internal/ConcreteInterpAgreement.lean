/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Agreement.Internal.SequentialAgreement
public import IsaWitness.ModelIface.Step.Agreement.Internal.ExceptionAdapterAgreement
public import IsaWitness.ModelIface.Step.Agreement.Internal.ExceptionAbortAgreement
public import IsaWitness.ModelIface.Step.Agreement.Internal.ConcreteMemoryCallReceipt
public import IsaWitness.ModelIface.Step.Projection.Internal.SystemProjection
public import IsaWitness.ModelIface.Step.Projection.Internal.StepLift
public import IsaWitness.ModelIface.Step.Projection.Internal.SystemWriteOverlap
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ConcreteInterpAgreement

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg
set_option autoImplicit false
set_option maxHeartbeats 2500000

public section

private def withRegs {α : Type} (r : Regs) : EStateM.Result (Sail.Error exception) State α →
    EStateM.Result (Sail.Error exception) State α
  | .ok v s => .ok v { s with regs := r }
  | .error e s => .error e { s with regs := r }

private theorem undef_regs {α : Type} (u : Undef α) (label : ChoiceLabel) (s : State) (r : Regs) :
    u.run label { s with regs := r } = withRegs r (u.run label s) := by
  cases u with
  | range lo hi =>
    by_cases h : lo ≤ hi <;>
      simp only [Undef.run, undefined_range_at, PreSail.undefined_range_at, h, ite_true, ite_false]
          <;> rfl
  | model g => cases g <;> rfl
  | bits | bool | int | nat | real => rfl

private theorem undef_keepsRegs {α : Type} (u : Undef α) (label : ChoiceLabel) (s : State) :
    withRegs s.regs (u.run label s) = u.run label s := by
  simpa only using (undef_regs u label s s.regs).symm

theorem sameNonRegs_undef {V : List Loc} {α : Type} (u : Undef α) (label : ChoiceLabel)
    (s t : State)
    (agree : Agree V s.regs t.regs) (h : SameNonRegs s t) :
    ResRel V SameNonRegs (u.run label s) (u.run label t) := by
  have e : u.run label t = withRegs t.regs (u.run label s) := by
    rw [← h]
    exact undef_regs _ _ _ _
  have keeps := undef_keepsRegs u label s
  rw [e]
  cases hrun : u.run label s with
  | ok v s' =>
    rw [hrun] at keeps
    have eq : s.regs = s'.regs := congrArg (fun
      | .ok _ (u : State) => u.regs
      | .error _ u => u.regs) keeps
    exact ⟨rfl, eq ▸ agree, rfl⟩
  | error err s' =>
    rw [hrun] at keeps
    have eq : s.regs = s'.regs := congrArg (fun
      | .ok _ (u : State) => u.regs
      | .error _ u => u.regs) keeps
    exact ⟨rfl, eq ▸ agree, rfl⟩


/-- Build the interpretation for the actual model handler from typed call-agreement proofs. -/
noncomputable def sailInterp {V : List Loc} {kinds : List CallKind}
    (agree : ∀ {α : Type} (c : Call α), c.kind ∈ kinds →
      ActionAgreement V SameNonRegs c.run) : Interp V kinds where
  H := Call.run
  M := SameNonRegs
  M_regs := sameNonRegs_regs
  M_bump := sameNonRegs_bump
  M_skip := sameNonRegs_skip
  undef := sameNonRegs_undef
  call := agree

theorem sailInterp_handler {V : List Loc} {kinds : List CallKind}
    (agree : ∀ {α : Type} (c : Call α), c.kind ∈ kinds →
      ActionAgreement V SameNonRegs c.run) {α : Type} (c : Call α) :
    (sailInterp agree).H c = c.run := by
  rfl

/-- The scoped read footprint of each concrete exception action. -/
def exceptionReads : Exc → List Loc
  | .alignmentAbort .. => ExceptionAbortAgreement.reads
  | .takeException .. => ExceptionEntryAgreement.reads
  | _ => ExceptionAdapterAgreement.enableReads

theorem exceptionReads_eq (e : Exc) :
    exceptionReads e = (match e with
      | .alignmentAbort .. => ExceptionAbortAgreement.reads
      | .takeException .. => ExceptionEntryAgreement.reads
      | _ => ExceptionAdapterAgreement.enableReads) := by rfl

theorem exceptionAction (e : Exc) : ActionRequires (exceptionReads e) e.run := by
  unfold ActionRequires
  intro V mem
  cases e with
  | callSupervisor imm => exact ExceptionAdapterAgreement.supervisorCall mem imm
  | softwareBreakpoint imm => exact ExceptionAdapterAgreement.softwareBreakpoint mem imm
  | spAlignmentFault => exact ExceptionAdapterAgreement.stackAlignmentFault mem
  | branchTargetException va => exact ExceptionAdapterAgreement.branchTargetFault mem va
  | undefinedFault => exact ExceptionAdapterAgreement.undefinedFault mem
  | systemAccessTrap el ec => exact ExceptionAdapterAgreement.systemTrap mem el ec
  | fpAccessTrap el => exact ExceptionAdapterAgreement.fpAccessTrap mem el
  | takeException el record ret off =>
      exact ExceptionEntryAgreement.takeException_agreement mem el record ret off
  | checkSupervisorTrap imm => exact ExceptionAdapterAgreement.supervisorTrap mem imm
  | alignmentAbort va acc =>
      exact actionRequires_run (ExceptionAbortAgreement.alignmentAbort va acc) mem

theorem barrierAction (b : Barrier) : ActionRequires [] (Call.barrier b).run := by
  unfold Call.run PreSail.sail_barrier
  exact (actionRequires_closed []).logEvent _

theorem barrierExtAction (b : Barrier) : ActionRequires [] (Call.barrierExt b).run := by
  unfold Call.run PreSail.sail_barrier_ext
  exact (actionRequires_closed []).logEvent _

/-- Agreement for an extended view covering all reads in a concrete call cover. -/
theorem callAgreementOfCover {V : List Loc} {kinds : List CallKind}
    (reads : {α : Type} → Call α → List Loc)
    (receipts : ∀ {α : Type} (c : Call α), c.kind ∈ kinds → ActionRequires (reads c) c.run)
    (covers : ∀ {α : Type} (c : Call α), c.kind ∈ kinds → ∀ l ∈ reads c, l ∈ V) :
    ∀ {α : Type} (c : Call α), c.kind ∈ kinds → ActionAgreement V SameNonRegs c.run := by
  intro α c hc
  exact actionRequires_run (receipts c hc) (covers c hc)

/-- The frozen Sail decoder on any view containing the form reads and all covered call reads. -/
theorem concreteDecodeProjection {form : Form} (W : FormWitness form)
    (hl : liftable systemProfile W.spec W.effects = true)
    (hfr : ∀ c ∈ W.spec.cases, ∀ (real : Type) [SailReal real] (x : W.spec.Fields),
      (c.prog real x).FramesOK)
    {V : List Loc}
    (reads : {α : Type} → Call α → List Loc)
    (receipts : ∀ {α : Type} (c : Call α), c.kind ∈ systemProfile.calls → ActionRequires (reads c)
        c.run)
    (covers : ∀ {α : Type} (c : Call α), c.kind ∈ systemProfile.calls → ∀ l ∈ reads c, l ∈ V)
    (base : ∀ l ∈ readClass systemProfile W.spec, l ∈ V) :
    ∀ c ∈ W.spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] (x : W.spec.Fields)
      (pc : Int) (s t : State), UserReady form s → UserReady form t →
      c.ctx.Holds s.regs → c.ctx.Holds t.regs → Agree V s.regs t.regs → SameNonRegs s t →
      ResRel V SameNonRegs ((__DecodeA64 (real := real) pc (W.spec.encode x) : SailM Unit) s)
        ((__DecodeA64 (real := real) pc (W.spec.encode x) : SailM Unit) t) := by
  let agree : ∀ {α : Type} (c : Call α), c.kind ∈ systemProfile.calls →
      ActionAgreement V SameNonRegs c.run := callAgreementOfCover reads receipts covers
  exact witness_projStep systemProfile W hl hfr (sailInterp agree) (sailInterp_handler agree) base
    (SystemWriteOverlap.systemWriteClass_compatible V)


end
end IsaWitness.Std.UserView.ConcreteInterpAgreement
