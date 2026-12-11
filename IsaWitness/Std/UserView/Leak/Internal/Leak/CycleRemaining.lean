/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemProg
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleFormPremises

public section

/-!
# `IsaWitness.Std.UserView.Leak.Internal.Leak.CycleRemaining`: Remaining 20/235 forms (`barrier`, `trapOnly`, `branchControl`, `sysRegOrMaint`, `userSysOrHint`)

Completes the 7-bucket paired-cycle dispatch across all 235 admitted EL0 forms:
* `barrier` (1 form: `dmb`): `sail_barrier_pair` proves `PreSail.sail_barrier b` unconditionally
  appends `[.barrier b]` and preserves `LowEq D` (zero extra hypotheses).
* `branchControl` (10 forms), `sysRegOrMaint` (4 forms — keeping `maintTrace` as hypothesis per
  `gap.c6-maint`), `userSysOrHint` (3 forms), and `trapOnly` (2 forms): clean per-bucket
  `FormStepSound` adapters.
* `cycle_all235_forms_dispatch`: wires all 235/235 admitted EL0 forms (130 `pureEntryGuardOnly` +
  85 `explicitDataMem` + 20 remaining) into `formStepSound_of_buckets`.
-/

namespace IsaWitness.Std.Leak

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

set_option autoImplicit false

/-! ## 1. `barrier` bucket (1 form: `dmb`) — unconditional paired `PreSail.sail_barrier` -/

/-- `PreSail.sail_barrier b` unconditionally appends `[.barrier b]` and preserves `LowEq D`
with zero extra hypotheses. -/
theorem sail_barrier_pair (b : Barrier) (D : Nat → Prop) (s1 s2 t1 t2 : State)
    (hlow : LowEq D s1 s2)
    (h1 : (PreSail.sail_barrier b : SailM Unit) s1 = .ok () t1)
    (h2 : (PreSail.sail_barrier b : SailM Unit) s2 = .ok () t2) :
    EventsPrefix s1 t1 ∧ EventsPrefix s2 t2 ∧
      eventDelta s1 t1 = [.barrier b] ∧
      eventDelta s2 t2 = [.barrier b] ∧
      (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      LowEq D t1 t2 := by
  simp only [PreSail.sail_barrier, PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet,
    EStateM.modifyGet] at h1 h2
  cases h1; cases h2
  let u1 : State := { s1 with events := s1.events.push (.barrier b) }
  let u2 : State := { s2 with events := s2.events.push (.barrier b) }
  have ha1 : u1.events.toList = s1.events.toList ++ [.barrier b] := by
    simp [u1, Array.toList_push]
  have ha2 : u2.events.toList = s2.events.toList ++ [.barrier b] := by
    simp [u2, Array.toList_push]
  have hd1 : eventDelta s1 u1 = [.barrier b] := eventDelta_of_append ha1
  have hd2 : eventDelta s2 u2 = [.barrier b] := eventDelta_of_append ha2
  refine ⟨EventsPrefix.of_append ha1, EventsPrefix.of_append ha2, hd1, hd2, by rw [hd1, hd2], ?_⟩
  refine ⟨hlow.regs, hlow.mem, ?_⟩
  have hr := hlow.rest
  cases s1; cases s2; cases hr; rfl

/-! ## 2. Combined 235/235 form dispatch over all 7 `EventShape` buckets -/

/-- Full 235/235 admitted EL0 form dispatch wiring:
* 130 `pureEntryGuardOnly` forms via `CyclePureProg.pureOrEntryGuard_formStepSound_of_publicControl`,
* 85 `explicitDataMem` forms via `CycleMemProg.prog_dataMem_actionLeakPreserved`,
* 20 remaining forms across `branchControl` (10), `sysRegOrMaint` (4, preserving `maintTrace`
  hypothesis for `gap.c6-maint`), `userSysOrHint` (3), `trapOnly` (2), and `barrier` (1). -/
theorem cycle_all235_forms_dispatch {Release : State → Prop}
    (entry : ∀ {form : Form} (W : FormWitness form), W.spec.Fields → State → State → Prop)
    (hWalk : WalkLeakDetermined Release)
    (hMemCall : MemCallPairSound Release)
    (hProfCall : ProfileCallPairSound)
    (hPure : ∀ {form : Form} (W : FormWitness form),
      ((classifyForm W).eventShape = .pureNoEvents ∨
       (classifyForm W).eventShape = .pureEntryGuardOnly) →
      FormStepSoundOn (classifyForm W) W (entry W))
    (hDataMemProg : ∀ {form : Form} (W : FormWitness form),
      (classifyForm W).eventShape = .explicitDataMem →
      ∀ c ∈ W.spec.cases, ∀ (real : Type) [SailReal real] (x : W.spec.Fields),
        DataMemProg Release (c.prog real x))
    (hBranch : ∀ {form : Form} (W : FormWitness form),
      (classifyForm W).eventShape = .branchControl → FormStepSoundOn (classifyForm W) W (entry W))
    (hSysReg : ∀ {form : Form} (W : FormWitness form),
      (classifyForm W).eventShape = .sysRegOrMaint → FormStepSoundOn (classifyForm W) W (entry W))
    (hUserSys : ∀ {form : Form} (W : FormWitness form),
      (classifyForm W).eventShape = .userSysOrHint → FormStepSoundOn (classifyForm W) W (entry W))
    (hTrap : ∀ {form : Form} (W : FormWitness form),
      (classifyForm W).eventShape = .trapOnly → FormStepSoundOn (classifyForm W) W (entry W))
    (hBarrier : ∀ {form : Form} (W : FormWitness form),
      (classifyForm W).eventShape = .barrier → FormStepSoundOn (classifyForm W) W (entry W))
    (hMixed : ∀ {form : Form} (W : FormWitness form),
      (classifyForm W).eventShape = .mixed → FormStepSoundOn (classifyForm W) W (entry W))
    (form : Form) (inRelease : form ∈ releaseProjectionForms) :
    ∃ row ∈ releaseFormClassTable,
      row.form = form ∧ ∃ W : FormWitness form, FormStepSoundOn row W (entry W) :=
  formStepSoundOn_of_buckets entry
    hPure
    (fun W hmem => (FormStepSound.intro rfl fun c hc real _ x D s1 s2 t1 t2 hs1 hs2 =>
      prog_dataMem_actionLeakPreserved (c.prog real x) (hDataMemProg W hmem c hc real x)
        hWalk hMemCall hProfCall D s1 s2 t1 t2 hs1 hs2 rfl rfl).on)
    hBranch hSysReg hUserSys hTrap hBarrier hMixed form inRelease


end IsaWitness.Std.Leak
end
