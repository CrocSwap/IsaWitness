/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureProg
public import IsaWitness.Std.Model.BtiStep
public import IsaWitness.Std.Kit.RangedBtiStep
public import IsaWitness.Std.Kit.GuardedBtiStep
public import IsaWitness.Std.Kit.RealBtiStep
public import IsaWitness.Std.Kit.FieldReadyBtiStep
public import IsaWitness.Std.Kit.GprResult

public section

/-!
# `IsaWitness.Std.UserView.Leak.Internal.Leak.CycleBtiPure`: Concrete `PublicControlProg` & `FormStepSound` for `BtiStep` kits

Discharges the shared `BtiStep` decode prefix (`SEE := see`, `bumps`, `btiFault` test,
`branchTargetException` call) once for all five `BtiStep` kit wrappers (`BtiStep`, `RangedBtiStep`,
`GuardedBtiStep`, `RealBtiStep`, `FieldReadyBtiStep`) and for `GprResult` pure GPR-writing
instructions.
-/

namespace IsaWitness.Std.Leak

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

set_option autoImplicit false

/-! ## 1. `haltedAt` and `btiFault` depend only on public registers -/

/-- `haltedAt` reads only `_EDSCR` and `MDCCSR_EL0`, both public. -/
theorem haltedAt_eq_of_userContentRegsEq {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    haltedAt r1 = haltedAt r2 := by
  unfold haltedAt
  have h32 : Register._EDSCR.get r1 = Register._EDSCR.get r2 := by
    show r1.bank_BitVec_32 ._EDSCR = r2.bank_BitVec_32 ._EDSCR
    rw [userContentRegsEq_bank_BitVec_32 h]
  have h64 : Register.MDCCSR_EL0.get r1 = Register.MDCCSR_EL0.get r2 :=
    userContentRegsEq_MDCCSR_EL0 h
  rw [h32, h64]

/-- `btiFault` reads only public registers (`InGuardedPage`, `PSTATE.BTYPE`, `BTypeCompatible`,
`_EDSCR`, `MDCCSR_EL0`). -/
theorem btiFault_eq_of_userContentRegsEq (s1 s2 : State) (h : UserContentRegsEq s1.regs s2.regs) :
    btiFault s1 = btiFault s2 := by
  unfold btiFault
  have hig : Register.InGuardedPage.get s1.regs = Register.InGuardedPage.get s2.regs := by
    show s1.regs.bank_Bool .InGuardedPage = s2.regs.bank_Bool .InGuardedPage
    rw [userContentRegsEq_bank_Bool h]
  have hbt : s1.regs.PSTATE.BTYPE = s2.regs.PSTATE.BTYPE := userContentRegsEq_PSTATE_BTYPE h
  have hbc : Register.BTypeCompatible.get s1.regs = Register.BTypeCompatible.get s2.regs :=
    userContentRegsEq_BTypeCompatible h
  have hhl : haltedAt s1.regs = haltedAt s2.regs := haltedAt_eq_of_userContentRegsEq h
  rw [hig, hbt, hbc, hhl]

/-! ## 2. `PublicControlProg` combinators for all five `BtiStep` kits -/

theorem bumps_publicControlProg (ks : List Nat) (p : Prog) (hp : PublicControlProg p) :
    PublicControlProg (BtiStep.bumps ks p) := by
  induction ks with
  | nil => exact hp
  | cons k ks ih => exact PublicControlProg.bump ih

theorem decodePrefix_publicControlProg (see : Int) (ks : List Nat) (p : Prog)
    (hp : PublicControlProg p) :
    PublicControlProg (BtiStep.decodePrefix see ks p) :=
  PublicControlProg.setRegs_preserves
    (fun _ _ h => userContentRegsEq_SEE_set see h)
    (bumps_publicControlProg ks p hp)

theorem btiStep_cases_publicControlProg {F : Type} (E : BtiStep.ExecSpec F) (see : Int)
    (ks : List Nat) (hexec : ∀ x, PublicControlProg (E.prog x)) :
    ∀ c ∈ BtiStep.cases E see ks, ∀ (real : Type) [SailReal real] (x : F),
      PublicControlProg (c.prog real x) := by
  intro c hc real _ x
  rcases List.mem_cons.mp hc with rfl | hc
  · exact decodePrefix_publicControlProg see ks (E.prog x) (hexec x)
  rcases List.mem_cons.mp hc with rfl | hc
  · exact decodePrefix_publicControlProg see ks _
      (PublicControlProg.test btiFault_eq_of_userContentRegsEq PublicControlProg.call (hexec x))
  cases hc

theorem guardedBtiStep_cases_publicControlProg {F : Type} (E : BtiStep.ExecSpec F)
    (reject : F → Bool) (see : Int) (ks : List Nat) (hexec : ∀ x, PublicControlProg (E.prog x)) :
    ∀ c ∈ GuardedBtiStep.cases E reject see ks, ∀ (real : Type) [SailReal real] (x : F),
      PublicControlProg (c.prog real x) := by
  intro c hc real _ x
  rcases List.mem_cons.mp hc with rfl | hc
  · apply decodePrefix_publicControlProg
    cases reject x <;> simp only [Bool.false_eq_true, ↓reduceIte, GuardedBtiStep.undef,
      GuardedBtiStep.afterDecode]
    · exact hexec x
    · exact PublicControlProg.raise
  rcases List.mem_cons.mp hc with rfl | hc
  · apply decodePrefix_publicControlProg
    cases reject x <;> simp only [Bool.false_eq_true, ↓reduceIte, GuardedBtiStep.undef,
      GuardedBtiStep.afterDecode]
    · exact PublicControlProg.test btiFault_eq_of_userContentRegsEq PublicControlProg.call (hexec x)
    · exact PublicControlProg.raise
  cases hc

theorem realBtiStep_cases_publicControlProg {F : Type} (E : RealBtiStep.ExecSpec F) (see : Int)
    (ks : List Nat)
    (hexec : ∀ (real : Type) [SailReal real] (x : F),
      PublicControlProg ((E.forCarrier real).prog x)) :
    ∀ c ∈ RealBtiStep.cases E see ks, ∀ (real : Type) [SailReal real] (x : F),
      PublicControlProg (c.prog real x) := by
  intro c hc real _ x
  rcases List.mem_cons.mp hc with rfl | hc
  · exact decodePrefix_publicControlProg see ks _ (hexec real x)
  rcases List.mem_cons.mp hc with rfl | hc
  · exact decodePrefix_publicControlProg see ks _
      (PublicControlProg.test btiFault_eq_of_userContentRegsEq PublicControlProg.call (hexec real x))
  cases hc

theorem fieldReadyBtiStep_cases_publicControlProg {F : Type} (E : BtiStep.ExecSpec F) (see : Int)
    (sites : F → List Nat) (hexec : ∀ x, PublicControlProg (E.prog x)) :
    ∀ c ∈ FieldReadyBtiStep.cases E see sites, ∀ (real : Type) [SailReal real] (x : F),
      PublicControlProg (c.prog real x) := by
  intro c hc real _ x
  rcases List.mem_cons.mp hc with rfl | hc
  · exact decodePrefix_publicControlProg see (sites x) (E.prog x) (hexec x)
  rcases List.mem_cons.mp hc with rfl | hc
  · exact decodePrefix_publicControlProg see (sites x) _
      (PublicControlProg.test btiFault_eq_of_userContentRegsEq PublicControlProg.call (hexec x))
  cases hc

/-! ## 3. `GprResult` pure GPR-writing programs -/

theorem gprResult_footprint_userContent (dst : BitVec 5) :
    ∀ l ∈ GprResult.footprint dst, isUserContentFootprintLoc l = true := by
  intro l hl
  unfold GprResult.footprint at hl
  split at hl
  · simp only [List.mem_singleton] at hl
    subst hl
    exact isUserContentFootprintLoc_gpr _
  · cases hl

theorem gprResult_prog_publicControlProg (draws : List Nat) (dst : BitVec 5)
    (value : Regs → BitVec 64) :
    PublicControlProg (GprResult.prog draws dst value) :=
  bumps_publicControlProg draws _
    (PublicControlProg.setRegs_footprint (gprResult_footprint_userContent dst) PublicControlProg.done)

theorem gprResult_execSpec_publicControlProg {F : Type} (draws : F → List Nat)
    (dst : F → BitVec 5) (value : F → Regs → BitVec 64)
    (congrValue : ∀ x r r', Agree Forms.AddSubShift.readsList r r' → value x r = value x r')
    (x : F) :
    PublicControlProg ((GprResult.execSpec draws dst value congrValue).prog x) :=
  gprResult_prog_publicControlProg (draws x) (dst x) (value x)

/-! ## 4. Direct `FormStepSound` constructors for `BtiStep` forms -/

theorem btiStep_formStepSound_of_exec {form : Form} (W : FormWitness form)
    (E : BtiStep.ExecSpec W.spec.Fields) (ks : List Nat)
    (hcases : W.spec.cases = BtiStep.cases E form.seeIndex ks)
    (hpure : (classifyForm W).eventShape = .pureNoEvents ∨
      (classifyForm W).eventShape = .pureEntryGuardOnly)
    (hexec : ∀ x, PublicControlProg (E.prog x)) :
    FormStepSound (classifyForm W) W :=
  pureOrEntryGuard_formStepSound_of_publicControl W hpure fun c hc real _ x => by
    rw [hcases] at hc
    exact btiStep_cases_publicControlProg E form.seeIndex ks hexec c hc real x

theorem guardedBtiStep_formStepSound_of_exec {form : Form} (W : FormWitness form)
    (E : BtiStep.ExecSpec W.spec.Fields) (reject : W.spec.Fields → Bool) (ks : List Nat)
    (hcases : W.spec.cases = GuardedBtiStep.cases E reject form.seeIndex ks)
    (hpure : (classifyForm W).eventShape = .pureNoEvents ∨
      (classifyForm W).eventShape = .pureEntryGuardOnly)
    (hexec : ∀ x, PublicControlProg (E.prog x)) :
    FormStepSound (classifyForm W) W :=
  pureOrEntryGuard_formStepSound_of_publicControl W hpure fun c hc real _ x => by
    rw [hcases] at hc
    exact guardedBtiStep_cases_publicControlProg E reject form.seeIndex ks hexec c hc real x

theorem realBtiStep_formStepSound_of_exec {form : Form} (W : FormWitness form)
    (E : RealBtiStep.ExecSpec W.spec.Fields) (ks : List Nat)
    (hcases : W.spec.cases = RealBtiStep.cases E form.seeIndex ks)
    (hpure : (classifyForm W).eventShape = .pureNoEvents ∨
      (classifyForm W).eventShape = .pureEntryGuardOnly)
    (hexec : ∀ (real : Type) [SailReal real] (x : W.spec.Fields),
      PublicControlProg ((E.forCarrier real).prog x)) :
    FormStepSound (classifyForm W) W :=
  pureOrEntryGuard_formStepSound_of_publicControl W hpure fun c hc real _ x => by
    rw [hcases] at hc
    exact realBtiStep_cases_publicControlProg E form.seeIndex ks hexec c hc real x

theorem fieldReadyBtiStep_formStepSound_of_exec {form : Form} (W : FormWitness form)
    (E : BtiStep.ExecSpec W.spec.Fields) (sites : W.spec.Fields → List Nat)
    (hcases : W.spec.cases = FieldReadyBtiStep.cases E form.seeIndex sites)
    (hpure : (classifyForm W).eventShape = .pureNoEvents ∨
      (classifyForm W).eventShape = .pureEntryGuardOnly)
    (hexec : ∀ x, PublicControlProg (E.prog x)) :
    FormStepSound (classifyForm W) W :=
  pureOrEntryGuard_formStepSound_of_publicControl W hpure fun c hc real _ x => by
    rw [hcases] at hc
    exact fieldReadyBtiStep_cases_publicControlProg E form.seeIndex sites hexec c hc real x


end IsaWitness.Std.Leak
end
