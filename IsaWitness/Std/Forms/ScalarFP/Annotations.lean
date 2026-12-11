/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.ScalarFP.Annotations.Defs
import all IsaWitness.Std.Forms.ScalarFP.Annotations.Defs
public import IsaWitness.Std.Forms.ScalarFP.Execution
public import IsaWitness.Std.Forms.ScalarFP.LawfulStep
public import IsaWitness.Std.Kit.SimdVectorEffects

public section

/-! Static effect bounds for scalar FP programs and their decoder wrapper. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdAccess IsaWitness.Std.VectorEnable
set_option autoImplicit false

namespace IsaWitness.Std.Forms.ScalarFP

private theorem finishEffects (fmt : Format) (dst : Fin 32) (seed : BitVec 128) (value : BitVec fmt.bits) :
    EffectsOf (finish fmt dst seed value) :=
  SimdReg.writeV_effects dst _ (by simp [writes]) (by decide : 514 ∈ choices)

theorem mergingEffects (fpcr : Regs → BitVec 64) {k : Bool → Prog}
    (tail : ∀ b, EffectsOf (k b)) : EffectsOf (askMerging fpcr k) := by
  unfold askMerging
  exact .test (ProgramEffects.askFullA64 fun _ => .test (tail true) (tail false)) (.test (tail true) (tail false))

theorem calculation_effects {α : Type} (fmt : Format) (dst mergeSource : Fin 32) (operands : Regs → α)
    (arithmetic : α → BitVec 64 → Effects (BitVec fmt.bits)) :
    EffectsOf (calculation fmt dst mergeSource operands arithmetic) := by
  have round (args : α) (seed : BitVec 128) :
      EffectsOf (.peek fpcrAt (fun current => (arithmetic args current).lower (finish fmt dst seed))) :=
    .peek (fun current => (arithmetic args current).lower_effects _
      (by simp [writes]) (by decide : CallKind.takeException ∈ calls)
      (by decide : 6 ∈ choices) (by decide : 137 ∈ choices) (by decide : 721 ∈ choices)
      (by intro l h; simp [choices, h]) (finishEffects fmt dst seed))
  have body (args : α) (fpcr : BitVec 64) : EffectsOf (accumulate fmt dst fpcr mergeSource (arithmetic args)) := by
    unfold accumulate
    apply mergingEffects
    intro merge
    cases merge
    · exact round args _
    · exact .peek (round args)
  unfold calculation
  exact ProgramEffects.checkFpen (by decide : CallKind.fpAccessTrap ∈ calls)
    (.peek fun args => .peek (body args))

theorem format_effects (ftype : BitVec 2) (program : Format → Prog)
    (each : ∀ fmt, EffectsOf (program fmt)) : EffectsOf (formatProgram ftype program) := by
  unfold formatProgram
  cases h : Format.select ftype
  · exact .raise _
  · rename_i fmt
    cases fmt
    · exact .test (each .half) (.raise _)
    · exact each .single
    · exact each .double

private theorem prefixEffects (see : Int) (ks : List Nat) {k : Prog}
    (tail : EffectsOf k) : EffectsOf (BtiStep.decodePrefix see ks k) := by
  refine .setRegs ?_ (.bumps ks tail)
  intro l h
  have eq : l = Loc.bInt .SEE := List.mem_singleton.mp h
  subst l
  simp [writes]

theorem spec_cases_effects {F : Type} (E : LawfulStep.LawfulExecSpec F)
    (body : ∀ (real : Type) [SailReal real] [SailReal.Laws real] (x : F), EffectsOf (E.prog real x))
    (see : Int) (ks : List Nat) (c : Case F) (hc : c ∈ RealBtiStep.cases E.total see ks)
    (real : Type) [SailReal real] (x : F) : EffectsOf (c.prog real x) := by
  have total : EffectsOf (E.total.prog real x) := by
    classical
    by_cases law : SailReal.Laws real
    · letI := law
      rw [E.total_prog]
      exact body real x
    · show EffectsOf ((Case.ofLawful [] E.prog .done).prog real x)
      simp only [Case.ofLawful, dite_eq_right law]
      exact .done
  simp only [RealBtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact prefixEffects see ks total
  · apply prefixEffects see ks
    exact .test (.call (fun _ => (by decide : CallKind.branchTargetException ∈ calls)) (fun _ => total)) total

end IsaWitness.Std.Forms.ScalarFP
