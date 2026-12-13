/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram
public import IsaWitness.ModelIface.Core.P.Kit.FeatureProgram.Defs
import IsaWitness.ModelIface.Core.P.Kit.FeatureProgram.Defs
public import IsaWitness.ModelIface.Core.P.Kit.FeatureGate

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

namespace IsaWitness.Std.FeatureProgram

-- CORE: adding read locations preserves a previously checked read footprint.
theorem reads_cons {ls : List Loc} {p : Prog} (extra : Loc) (h : p.Reads ls) :
    p.Reads (extra :: ls) := by
  have narrow {r r' : Regs} (h : Agree (extra :: ls) r r') : Agree ls r r' :=
    fun l hl => h l (List.mem_cons_of_mem _ hl)
  induction h with
  | done => exact .done
  | setRegs h _ ih => exact .setRegs (fun s s' r r' hs hr => h s s' r r' (narrow hs) (narrow hr)) ih
  | bump _ ih => exact .bump ih
  | skip h _ ih => exact .skip (fun r r' hr => h r r' (narrow hr)) ih
  | peek h _ ih => exact .peek (fun r r' hr => h r r' (narrow hr)) ih
  | choose _ ih => exact .choose ih
  | test h _ _ ih1 ih2 => exact .test (fun s s' hr => h s s' (narrow hr)) ih1 ih2
  | call h _ ih => exact .call (fun s s' hr => h s s' (narrow hr)) ih
  | raise h => exact .raise (fun s s' hr => h s s' (narrow hr))


/-- (D661) `wrap`'s proof component (the v10 `prog_reads` term). -/
instance wrapProofs : WrapProofs :=
  ⟨fun f spec x => .test (fun _ _ h => FeatureGate.feature_agree f h (List.Mem.head _))
    (reads_cons _ (spec.prog_reads x)) (.raise (fun _ _ _ => rfl))⟩

theorem exec_eq {F : Type} (f : Feature) {model : F → SailM Unit} {spec : BtiStep.ExecSpec F}
    (h : BtiStep.ExecEq model spec) : BtiStep.ExecEq (body f model) (wrap f spec) := by
  intro x s el0
  cases hf : featureAt s.regs f <;>
    simp only [body, FeatureGate.guard, wrap, Prog.run_test, hf, Bool.false_eq_true, ↓reduceIte,
        Prog.run_raise]
  · rfl
  · exact h x s el0

end IsaWitness.Std.FeatureProgram
