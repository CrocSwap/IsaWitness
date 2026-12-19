/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.WalkDefs
public import IsaWitness.ModelIface.Step.Kit.UserView

public noncomputable section

namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
set_option autoImplicit false

/-- Classification ignores written values. -/
theorem ObsItem.ofEvent_erase (e : Event) : ObsItem.ofEvent (eraseValue e) = ObsItem.ofEvent e := by
  cases e with
  | memWrite pa n va k v tag => cases k <;> rfl
  | _ => rfl

/-- The typed observation factors through the erased event log and starting PC. -/
theorem typedLeak_of_cycleLeak {s1 t1 s2 t2 : State} (h : cycleLeak s1 t1 = cycleLeak s2 t2) :
    typedLeak s1 t1 = typedLeak s2 t2 := by
  have hpc := congrArg Prod.fst h
  have hes := congrArg (List.map ObsItem.ofEvent ∘ Prod.snd) h
  simp only [cycleLeak, Function.comp, List.map_map] at hpc hes
  have e : (ObsItem.ofEvent ∘ eraseValue) = ObsItem.ofEvent := funext ObsItem.ofEvent_erase
  rw [e] at hes
  simp only [typedLeak, hpc, hes]

end IsaWitness.Std.Leak
