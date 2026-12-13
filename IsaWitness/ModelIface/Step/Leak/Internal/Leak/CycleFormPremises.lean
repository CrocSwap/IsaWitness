/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleSkeleton
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleSkeleton
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
namespace IsaWitness.Std.Leak
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false

/-- The paired-cycle guarantee for actions reached under a pair of entry conditions. -/
def ActionLeakPreservedOn (entry : State → State → Prop) (act : SailM Unit) : Prop :=
  ∀ (D : Nat → Prop) (s1 s2 t1 t2 : State),
    entry s1 s2 →
    LowEq D s1 s2 →
    act s1 = .ok () t1 →
    act s2 = .ok () t2 →
    (∀ pa ∈ nonDataReadBytes (eventDelta s1 t1), ¬ D pa) →
    dataVATrace (eventDelta s1 t1) = dataVATrace (eventDelta s2 t2) →
    maintTrace (eventDelta s1 t1) = maintTrace (eventDelta s2 t2) →
    t1.regs._PC = t2.regs._PC →
    (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2

/-- A paired-cycle guarantee with entry conditions indexed by the exact decoded fields,
scoped via `ProgSafeOn` to the actual starting states `(s1, s2)` (never quantifying over
untaken `.test` branches or raw non-release states). -/
def FormStepSoundOn {form : Form} (row : FormClassRow) (W : FormWitness form)
    (entry : W.spec.Fields → State → State → Prop) : Prop :=
  row = classifyForm W ∧
  ∀ (c : Case W.spec.Fields), c ∈ W.spec.cases →
    ∀ (real : Type) [SailReal real] (x : W.spec.Fields),
      ∀ (D : Nat → Prop) (s1 s2 t1 t2 : State),
        ProgSafeOn (fun s => s = s1) (c.prog real x) →
        ProgSafeOn (fun s => s = s2) (c.prog real x) →
        entry x s1 s2 →
        LowEq D s1 s2 →
        (c.prog real x).run s1 = .ok () t1 →
        (c.prog real x).run s2 = .ok () t2 →
        (∀ pa ∈ nonDataReadBytes (eventDelta s1 t1), ¬ D pa) →
        dataVATrace (eventDelta s1 t1) = dataVATrace (eventDelta s2 t2) →
        maintTrace (eventDelta s1 t1) = maintTrace (eventDelta s2 t2) →
        t1.regs._PC = t2.regs._PC →
        (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
          LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2

theorem FormStepSoundOn.of_action {form : Form} {row : FormClassRow} {W : FormWitness form}
    {entry : W.spec.Fields → State → State → Prop}
    (hrow : row = classifyForm W)
    (hcases : ∀ (c : Case W.spec.Fields), c ∈ W.spec.cases →
      ∀ (real : Type) [SailReal real] (x : W.spec.Fields),
        ActionLeakPreservedOn (entry x) (c.prog real x).run) :
    FormStepSoundOn row W entry :=
  ⟨hrow, fun c hc real _ x D s1 s2 t1 t2 _ _ hent hlow r1 r2 pub va maint pc =>
    hcases c hc real x D s1 s2 t1 t2 hent hlow r1 r2 pub va maint pc⟩

theorem FormStepSound.on {form : Form} {row : FormClassRow} {W : FormWitness form}
    {entry : W.spec.Fields → State → State → Prop} (h : FormStepSound row W) :
    FormStepSoundOn row W entry := by
  refine ⟨h.1, ?_⟩
  intro c hc real _ x D s1 s2 t1 t2 hs1 hs2 _ low r1 r2 pub va maint pc
  exact h.2 c hc real x D s1 s2 t1 t2 hs1 hs2 low r1 r2 pub va maint pc


/-- Generic 7-bucket `EventShape` dispatch over all 235 admitted EL0 forms in
`releaseFormClassTable`, consuming `FormStepSoundOn` (entry-scoped, e.g. EL0 AArch64 release
entry) for every row — never unscoped `FormStepSound`. -/
theorem formStepSoundOn_of_buckets
    (entry : ∀ {form : Form} (W : FormWitness form), W.spec.Fields → State → State → Prop)
    (hPure : ∀ {form : Form} (W : FormWitness form),
      (classifyForm W).eventShape = .pureNoEvents ∨
      (classifyForm W).eventShape = .pureEntryGuardOnly →
      FormStepSoundOn (classifyForm W) W (entry W))
    (hDataMem : ∀ {form : Form} (W : FormWitness form),
      (classifyForm W).eventShape = .explicitDataMem →
      FormStepSoundOn (classifyForm W) W (entry W))
    (hBranch : ∀ {form : Form} (W : FormWitness form),
      (classifyForm W).eventShape = .branchControl →
      FormStepSoundOn (classifyForm W) W (entry W))
    (hSysReg : ∀ {form : Form} (W : FormWitness form),
      (classifyForm W).eventShape = .sysRegOrMaint →
      FormStepSoundOn (classifyForm W) W (entry W))
    (hUserSys : ∀ {form : Form} (W : FormWitness form),
      (classifyForm W).eventShape = .userSysOrHint →
      FormStepSoundOn (classifyForm W) W (entry W))
    (hTrap : ∀ {form : Form} (W : FormWitness form),
      (classifyForm W).eventShape = .trapOnly →
      FormStepSoundOn (classifyForm W) W (entry W))
    (hBarrier : ∀ {form : Form} (W : FormWitness form),
      (classifyForm W).eventShape = .barrier →
      FormStepSoundOn (classifyForm W) W (entry W))
    (hMixed : ∀ {form : Form} (W : FormWitness form),
      (classifyForm W).eventShape = .mixed →
      FormStepSoundOn (classifyForm W) W (entry W))
    (form : Form) (inRelease : form ∈ releaseProjectionForms) :
    ∃ row ∈ releaseFormClassTable,
      row.form = form ∧ ∃ W : FormWitness form, FormStepSoundOn row W (entry W) := by
  obtain ⟨row, hrow, hform, W, hcls, _⟩ := releaseFormClassTable_lookup form inRelease
  refine ⟨row, hrow, hform, W, ?_⟩
  subst hcls
  cases hshape : (classifyForm W).eventShape with
  | pureNoEvents => exact hPure W (.inl hshape)
  | pureEntryGuardOnly => exact hPure W (.inr hshape)
  | explicitDataMem => exact hDataMem W hshape
  | branchControl => exact hBranch W hshape
  | sysRegOrMaint => exact hSysReg W hshape
  | userSysOrHint => exact hUserSys W hshape
  | trapOnly => exact hTrap W hshape
  | barrier => exact hBarrier W hshape
  | mixed => exact hMixed W hshape

end IsaWitness.Std.Leak
end
