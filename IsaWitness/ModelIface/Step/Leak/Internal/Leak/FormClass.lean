/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.ModelIface.Step.UserView.ReleaseProjection
public import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.TakeException
public import IsaWitness.ModelIface.Step.Interface.Ready

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
@[expose] public section

/-!
# `IsaWitness.Std.UserView.Leak.Internal.Leak.FormClass`: Per-form dependence classification for `UserCycleLeakDetermined`

Family-agnostic, generated classification of every admitted EL0 instruction form from its
kernel-checked L1 `FormWitness` (`FormSpec` + `FormEffects`) and Sail's `UserContentRegsEq`
(`IsaWitness.Std.Leak.userContentOf`).

Format coordinated with `burn-5` (cycle owner, `8b22`):
* `addrDeps : List Loc` — locations whose values feed effective addresses (and thus walks / cache sets).
* `ctrlDeps : List Loc` — locations that feed next PC or fault/exception decisions; `hasDataDepNonContentControl`
  is derived directly from `ctrlDeps`.
* `intrinsicNonContentWrites`, `speProfileWrites`, `branchControlWrites`, `hasSysRegWrite`,
  `eventShape`, `isCacheMaintOperandForm` (feeds `gap.c6-maint`).
* `FormClassSound` & `pureOrEntryGuard_formClassSound` — kernel-checked soundness theorems linking
  the classification directly to `cycleLeak`, discharging all 130 `pureEntryGuardOnly` forms
  (every pure integer ALU, pure SIMD/FP, and `bti` form) automatically.
-/

namespace IsaWitness.Std.Leak

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

set_option autoImplicit false

/-! ## 1. Register location classification (matching `userContentOf`) -/

def EventShape.label : EventShape → String
  | .pureNoEvents => "pureNoEvents"
  | .pureEntryGuardOnly => "pureEntryGuardOnly"
  | .branchControl => "branchControl"
  | .explicitDataMem => "explicitDataMem"
  | .barrier => "barrier"
  | .userSysOrHint => "userSysOrHint"
  | .sysRegOrMaint => "sysRegOrMaint"
  | .trapOnly => "trapOnly"
  | .mixed => "mixed"

private theorem classifyNonGuard_ne_pure (a b c d e f : Bool) :
    classifyNonGuard a b c d e f ≠ .pureNoEvents ∧
    classifyNonGuard a b c d e f ≠ .pureEntryGuardOnly := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

/-- `UserContentRegsEq` implies equal `_PC` (since `_PC` is outside `userContentOf`). -/
theorem userContentRegsEq_pc {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) : r1._PC = r2._PC := by
  have hpc := congrArg Regs._PC h
  exact hpc.symm

/-- If a form is classified `.pureNoEvents` or `.pureEntryGuardOnly`, every call in
`W.effects.calls` satisfies `isEntryGuardCall`. -/
theorem pureOrEntryGuard_calls {form : Form} (W : FormWitness form)
    (hpure : (classifyForm W).eventShape = .pureNoEvents ∨
      (classifyForm W).eventShape = .pureEntryGuardOnly) :
    W.effects.calls.all isEntryGuardCall = true := by
  unfold classifyForm classifyEventShape at hpure
  by_cases h1 : (W.effects.calls.isEmpty && !W.effects.raises) = true
  · simp only [Bool.and_eq_true] at h1
    rw [List.isEmpty_iff.mp h1.1]
    rfl
  · by_cases h2 : W.effects.calls.all isEntryGuardCall = true
    · exact h2
    · exfalso
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hpure
      rcases hpure with hp | hp
      · exact (classifyNonGuard_ne_pure _ _ _ _ _ _).1 hp
      · exact (classifyNonGuard_ne_pure _ _ _ _ _ _).2 hp

/-- A `SailM` action never returns `.ok`. -/
private abbrev ActionNoOk {α : Type} (m : SailM α) : Prop :=
  ∀ s a t, m s ≠ .ok a t

private theorem noOk_bind_r {α β : Type} {x : SailM α} {k : α → SailM β}
    (hk : ∀ a, ActionNoOk (k a)) :
    ActionNoOk (x >>= k) := by
  intro s b t h
  change EStateM.bind x k s = .ok b t at h
  cases ox : x s with
  | error e u => simp only [EStateM.bind, ox] at h; cases h
  | ok a u => simp only [EStateM.bind, ox] at h; exact hk a u b t h

/-- `AArch64_BranchTargetException` always unwinds via `AArch64_TakeException` and never returns `.ok`. -/
theorem branchTargetException_noOk (va : BitVec 52) :
    ∀ s a t, AArch64_BranchTargetException va s ≠ .ok a t := by
  unfold AArch64_BranchTargetException
  refine noOk_bind_r fun _ => noOk_bind_r fun _ => noOk_bind_r fun _ =>
    noOk_bind_r fun _ => noOk_bind_r fun target_el =>
      IsaWitness.Std.UserView.Decode.takeException_noOk target_el _ _ _

/-- `AArch64_AdvSIMDFPAccessTrap` always unwinds via `AArch64_TakeException` and never returns `.ok`. -/
theorem fpAccessTrap_noOk (target : BitVec 2) :
    ∀ s a t, AArch64_AdvSIMDFPAccessTrap target s ≠ .ok a t := by
  unfold AArch64_AdvSIMDFPAccessTrap
  refine noOk_bind_r fun _ => noOk_bind_r fun _ => noOk_bind_r fun route_to_el2 => ?_
  cases route_to_el2 with
  | true =>
    simp only [↓reduceIte]
    exact noOk_bind_r fun _ => IsaWitness.Std.UserView.Decode.takeException_noOk _ _ _ _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact noOk_bind_r fun _ => noOk_bind_r fun _ =>
      IsaWitness.Std.UserView.Decode.takeException_noOk _ _ _ _

/-- Every entry-guard `Call` (`branchTargetException`, `fpAccessTrap`, `takeException`)
unwinds via `AArch64_TakeException` and never returns `.ok`. -/
theorem entryGuardCall_noOk {α : Type} (c : Call α) (hc : isEntryGuardCall c.kind = true) :
    ∀ s a t, c.run s ≠ .ok a t := by
  cases c with
  | exc e =>
    cases e with
    | branchTargetException va => exact branchTargetException_noOk va
    | fpAccessTrap el => exact fpAccessTrap_noOk el
    | takeException el rec ret off => exact IsaWitness.Std.UserView.Decode.takeException_noOk el rec ret off
    | callSupervisor _ | softwareBreakpoint _ | spAlignmentFault | undefinedFault
    | systemAccessTrap _ _ | checkSupervisorTrap _ | alignmentAbort _ _ =>
      simp [Call.kind, Exc.kind, isEntryGuardCall] at hc
  | mem m =>
    cases m <;> simp [Call.kind, Mem.Call.kind, isEntryGuardCall] at hc
  | sys op =>
    cases op <;> simp [Call.kind, isEntryGuardCall] at hc
  | userSys op =>
    cases op <;> simp [Call.kind, isEntryGuardCall] at hc
  | barrier _ | barrierExt _ | profile _ | debug _ | failDsbTransaction | pac _ | query _ | defect _ =>
    simp [Call.kind, isEntryGuardCall] at hc

private theorem occLabel_events (k : Nat) (s : State) :
    ∃ l s', (PreSail.occLabel k : SailM ChoiceLabel) s = .ok l s' ∧ s'.events = s.events := by
  refine ⟨_, _, rfl, ?_⟩
  rfl

/-- `skipSites` never appends to `events`. -/
theorem skipSites_events (ks : List Nat) (s t : State)
    (h : skipSites ks s = .ok () t) : t.events = s.events := by
  induction ks generalizing s with
  | nil =>
    simp only [skipSites, pure, EStateM.pure] at h
    cases h; rfl
  | cons k ks ih =>
    obtain ⟨l, s', hocc, hev⟩ := occLabel_events k s
    simp only [skipSites, bind, EStateM.bind, hocc] at h
    exact (ih s' h).trans hev

/-- Any `Prog` whose `Calls` are all entry-guard calls (`branchTargetException`, `fpAccessTrap`,
`takeException`) never appends to `events` on any `.ok () t` execution. -/
theorem prog_entryGuardOnly_events (p : Prog) (cs : List CallKind)
    (hcalls : p.Calls cs) (hguard : cs.all isEntryGuardCall = true)
    (hsafe : p.Safe) (s t : State) (hrun : p.run s = .ok () t) : t.events = s.events := by
  induction p generalizing s with
  | done =>
    simp only [Prog.run, pure, EStateM.pure] at hrun
    cases hrun; rfl
  | setRegs g fp frames k ih =>
    cases hcalls with
    | setRegs hk =>
      cases hsafe with
      | setRegs hs =>
        simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
          set, MonadStateOf.set, EStateM.set] at hrun
        exact ih hk hs { s with regs := g s s.regs } hrun
  | bump site k ih =>
    cases hcalls with
    | bump hk =>
      cases hsafe with
      | bump hs =>
        obtain ⟨l, s', hocc, hev⟩ := occLabel_events site s
        simp only [Prog.run, bind, EStateM.bind, hocc] at hrun
        exact (ih hk hs s' hrun).trans hev
  | skip ks k ih =>
    cases hcalls with
    | skip hk =>
      cases hsafe with
      | skip hs =>
        simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at hrun
        cases o : skipSites (ks s.regs) s with
        | error e u => rw [o] at hrun; cases hrun
        | ok a u =>
          rw [o] at hrun
          exact (ih hk hs u hrun).trans (skipSites_events (ks s.regs) s u o)
  | peek f k ih =>
    cases hcalls with
    | peek hk =>
      cases hsafe with
      | peek hs =>
        simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at hrun
        exact ih (f s.regs) (hk (f s.regs)) (hs (f s.regs)) s hrun
  | choose site u k ih =>
    cases hcalls with
    | choose hk =>
      cases hsafe with
      | choose hu hs =>
        obtain ⟨l, s', hocc, hev⟩ := occLabel_events site s
        obtain ⟨v, hv⟩ := undef_pure u hu l s'
        simp only [Prog.run, bind, EStateM.bind, hocc] at hrun; rw [hv] at hrun
        exact (ih v (hk v) (hs v) s' hrun).trans hev
  | test c t' e' iht ihe =>
    cases hcalls with
    | test hct hce =>
      cases hsafe with
      | test hst hse =>
        simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at hrun
        by_cases hc : c s = true
        · simp only [hc, ite_true] at hrun; exact iht hct hst s hrun
        · simp only [hc] at hrun; exact ihe hce hse s hrun
  | call c k _ =>
    cases hcalls with
    | call hmem _ =>
      simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at hrun
      cases o : (c s).run s with
      | error e u => rw [o] at hrun; cases hrun
      | ok a u =>
        have hgc : isEntryGuardCall (c s).kind = true :=
          List.all_eq_true.mp hguard (c s).kind (hmem s)
        exact False.elim (entryGuardCall_noOk (c s) hgc s a u o)
  | raise e =>
    simp only [Prog.run] at hrun
    cases hrun

/-- Every `.pureNoEvents` or `.pureEntryGuardOnly` form produces an empty `eventDelta` on any
`.ok () t` decode-execute step (covers all 130 pure integer ALU, SIMD/FP, and `bti` forms). -/
theorem pureOrEntryGuard_eventDelta_empty {form : Form} (W : FormWitness form)
    (hpure : (classifyForm W).eventShape = .pureNoEvents ∨
      (classifyForm W).eventShape = .pureEntryGuardOnly)
    (c : Case W.spec.Fields) (hc : c ∈ W.spec.cases) (real : Type) [SailReal real]
    (x : W.spec.Fields) (hsafe : (c.prog real x).Safe) (s t : State)
    (hrun : (c.prog real x).run s = .ok () t) :
    eventDelta s t = [] := by
  have hguard := pureOrEntryGuard_calls W hpure
  have hpc := W.effects.calls_ok c hc real x
  have hev := prog_entryGuardOnly_events (c.prog real x) W.effects.calls hpc hguard hsafe s t hrun
  unfold eventDelta
  rw [hev]
  simp [Array.extract_eq_empty_of_le]

/-- Automatic kernel-checked `FormClassSound` for every `.pureNoEvents` or `.pureEntryGuardOnly`
form (discharges 130/235 admitted EL0 forms immediately). -/
theorem pureOrEntryGuard_formClassSound {form : Form} (W : FormWitness form)
    (hpure : (classifyForm W).eventShape = .pureNoEvents ∨
      (classifyForm W).eventShape = .pureEntryGuardOnly) :
    FormClassSound (classifyForm W) W := by
  refine ⟨rfl, ?_⟩
  intro c hc real _ x s1 s2 t1 t2 hsafe hregs _ _ _ _ _ hrun1 hrun2
  have he1 := pureOrEntryGuard_eventDelta_empty W hpure c hc real x hsafe s1 t1 hrun1
  have he2 := pureOrEntryGuard_eventDelta_empty W hpure c hc real x hsafe s2 t2 hrun2
  have hpc := userContentRegsEq_pc hregs
  simp only [cycleLeak, he1, he2, hpc]


end IsaWitness.Std.Leak
end
