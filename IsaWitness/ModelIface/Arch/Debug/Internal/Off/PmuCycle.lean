/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.Pmu

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! # `CountPMUEvents` for the cycle counter succeeds under the user-context facts (census group 4).

`AArch64_PMUCycle` / `AArch64_IncrementCycleCounter` call `CountPMUEvents CYCLE_COUNTER_ID` (31).
With the PMU
enabled (no `pmuOff`), that call runs in the step; it returns without an assertion failure and keeps
every register
(its oracle draws only advance `choiceOcc` / `choiceState`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.StepRuntime

namespace IsaWitness.Std.Debug.Off
set_option maxRecDepth 100000

set_option maxHeartbeats 4000000 in
set_option pilot.evalCompositionalNative false in
drive_interface cnt31_native, cnt31_eq, cnt31_spec : fun (s : State) (hel : s.regs.PSTATE.EL = 0#2)
    (h1 : s.regs.FeatureImpl[1] = false) (h2 : s.regs.FeatureImpl[2] = false) (h3 :
        s.regs.FeatureImpl[3] = false) =>
  CountPMUEvents 31 s

set_option maxHeartbeats 0 in
theorem cnt31_regs (t : State) (hf : PmuFacts t.regs) :
    QRE (fun _ u => u.regs = t.regs) (CountPMUEvents 31 t) := by
  rw [cnt31_spec t hf.el0 hf.f1 hf.f2 hf.f3]
  have hs := sec_bits t hf.sec
  have h1 := hf.f1
  have h2 := hf.f2
  have h3 := hf.f3
  have h4 := hf.f4
  have hpc0 := hf.cnt0
  have hpc := hf.cnt
  repeat' (first
    | apply qre_resume
    | (apply qre_dite <;> intro _) | (apply qre_ite <;> intro _)
    | (refine qre_loop (fun u => u.regs = t.regs) (by with_reducible rfl) (fun i m v u hu => ?_)
         (fun b u hu => ?_)
       all_goals (try simp only [Membership.mem] at m)
       all_goals (try dsimp only at m)
       all_goals (try simp only [show (1:Int) > 0 from by decide, ite_true, Int.emod_one, and_true]
                        at m))
    | (apply qre_ok; try dsimp only))
  all_goals try (first | with_reducible rfl | with_reducible exact hu)
  all_goals try (exfalso; omega)
  all_goals try (exfalso; (simp_all; done))
  all_goals try (exfalso; cases h7 : t.regs.FeatureImpl[7] <;> simp_all; done)
  all_goals (exfalso
             have bv1 : ∀ x : BitVec 1, x = 0#1 ∨ x = 1#1 := by decide
             rcases bv1
               (Sail.BitVec.extractLsb (t.regs.bank_BitVec_64 Bank_BitVec_64.SCR_EL3) 62 62) with
                   hb | hb <;>
             cases h7 : t.regs.FeatureImpl[7] <;> simp_all (config := {decide := true}))

/-- Census basis: under the user context, the cycle-counter `CountPMUEvents` call never fails an
  assertion. -/
theorem cnt31_ok (s : State) (hu : UserCtx s) : ∃ b t, CountPMUEvents 31 s = .ok b t := by
  obtain ⟨b, t, h, -⟩ := cnt31_regs s (PmuFacts.of_userCtx hu)
  exact ⟨b, t, h⟩

end IsaWitness.Std.Debug.Off
