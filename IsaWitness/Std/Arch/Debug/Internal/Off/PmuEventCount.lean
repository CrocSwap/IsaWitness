/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Arch.Debug.Internal.Off.Pmu

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.StepRuntime

namespace IsaWitness.Std.Debug.Off
set_option autoImplicit false
set_option maxRecDepth 100000

set_option maxHeartbeats 4000000 in
set_option pilot.evalCompositionalNative false in
drive_interface eventCount_native, eventCount_eq, eventCount_spec :
  fun (s : State) (idx : Nat) (hel : s.regs.PSTATE.EL = 0#2)
      (h1 : s.regs.FeatureImpl[1] = false) (h2 : s.regs.FeatureImpl[2] = false)
      (h3 : s.regs.FeatureImpl[3] = false) (h4 : s.regs.FeatureImpl[4] = true)
      (hidx : (idx : Int) < s.regs.bank_Int .NUM_PMU_COUNTERS) =>
    CountPMUEvents idx s


-- CORE: follow CountPMUEvents' generated decision tree under one valid event index.
set_option maxHeartbeats 1000000 in
theorem eventCount_regs (s : State) (hf : PmuFacts s.regs) (idx : Nat)
    (implemented : (idx : Int) < s.regs.bank_Int .NUM_PMU_COUNTERS) :
    QRE (fun _ t => t.regs = s.regs) (CountPMUEvents idx s) := by
  rw [eventCount_spec s idx hf.el0 hf.f1 hf.f2 hf.f3 hf.f4 implemented]
  have hs := sec_bits s hf.sec
  have h1 := hf.f1
  have h2 := hf.f2
  have h3 := hf.f3
  have h4 := hf.f4
  have hn0 := hf.cnt0
  have hn := hf.cnt
  have hix : idx < 31 := by omega
  repeat' (first
    | apply qre_resume
    | (apply qre_dite <;> intro _) | (apply qre_ite <;> intro _)
    | (refine qre_loop (fun u => u.regs = s.regs) (by with_reducible rfl) (fun i m v u hu => ?_) (fun b u hu => ?_)
       all_goals (try simp only [Membership.mem] at m)
       all_goals (try dsimp only at m)
       all_goals (try simp only [show (1:Int) > 0 from by decide, ite_true, Int.emod_one, and_true] at m))
    | (apply qre_ok; try dsimp only))
  all_goals try (first | with_reducible rfl | with_reducible exact hu)
  all_goals try (exfalso; omega)
  all_goals try (exfalso; (simp_all; done))
  all_goals try (exfalso; cases h7 : s.regs.FeatureImpl[7] <;> simp_all; done)
  all_goals (exfalso
             have bv1 : ∀ x : BitVec 1, x = 0#1 ∨ x = 1#1 := by decide
             rcases bv1
               (Sail.BitVec.extractLsb (s.regs.bank_BitVec_64 Bank_BitVec_64.SCR_EL3) 62 62) with hb | hb <;>
             cases h7 : s.regs.FeatureImpl[7] <;> simp_all (config := {decide := true}))


end IsaWitness.Std.Debug.Off
