/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Fault.LevelWrite
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Regime
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Regime
public import IsaWitness.ModelIface.Step.Shims
variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure.WKeep IsaWitness.Std.Leak.WalkRegime
open IsaWitness.Std.Translate
namespace IsaWitness.Std.Leak.AtEL
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem hostEnabled (r : Regs) (hr : regimeV r = some .Regime_EL20) :
    el2EnabledR r = true := by
  unfold regimeV at hr
  cases he : secV r.PSTATE.EL r <;> simp only [he, Option.map_none, Option.map_some] at hr
  · cases hr
  split at hr
  · cases hr
  split at hr
  · rename_i host
    simp only [host0R, Bool.and_eq_true] at host
    exact host.1.2
  · cases hr

theorem regimeLevel (s : State) (user : s.regs.PSTATE.EL = EL0)
    (off : featureAt s.regs .FEAT_RME = false)
    (host : runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (v : BitVec 2) (target : v = EL1 ∨ v = EL2) :
    runVal (TranslationRegime EL0) (W level v s) = some .Regime_EL20 := by
  rw [runVal_regime s off] at host
  rw [runVal_regime _ (show featureAt (W level v s).regs .FEAT_RME = false from off)]
  have enabled := hostEnabled _ host
  have eq : secV (W level v s).regs.PSTATE.EL (W level v s).regs = secV s.regs.PSTATE.EL s.regs :=
    by
    rw [user]
    change secV v s.regs = secV EL0 s.regs
    rcases target with rfl | rfl <;> simp [secV, enabled, EL0, EL1, EL2, EL3]
  unfold regimeV
  rw [eq]
  exact host
end IsaWitness.Std.Leak.AtEL
