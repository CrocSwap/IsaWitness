/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Debug.Defs.Off.Pmu
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.Base
public import IsaWitness.ModelIface.Arch.Exception.Internal.RestoreAlg
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopOk
public import IsaWitness.ModelIface.Core.Tools.FootprintProjection
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.PmuFrames
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.PmuCntDrive

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure.CS IsaWitness.Std.Kit.StepRuntime
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.Debug.Off
set_option maxRecDepth 100000


set_option maxHeartbeats 4000000 in
theorem cnt_regs (t : State) (hf : PmuFacts t.regs) (h202 : t.regs.FeatureImpl[202] = true) :
    QRE (fun _ u => u.regs = t.regs) (CountPMUEvents 32 t) := by
  rw [cnt_spec t hf.el0 hf.f1 hf.f2 hf.f3 hf.f4 h202]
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
    | (refine qre_loop (fun u => u.regs = t.regs) (by with_reducible rfl)
         (fun i m v u hu => ?_) (fun b u hu => ?_)
       all_goals (try simp only [Membership.mem] at m)
       all_goals (try dsimp only at m)
       all_goals (try simp only [show (1:Int) > 0 from by decide, ite_true, Int.sub_zero,
         Int.emod_one, and_true] at m))
    | (apply qre_ok; try dsimp only))
  all_goals try (first | with_reducible rfl | with_reducible exact hu)
  all_goals try (exfalso; omega)
  all_goals try (exfalso; (simp_all; done))
  all_goals try (exfalso; cases h7 : t.regs.FeatureImpl[7] <;> simp_all; done)
  all_goals (exfalso
             have bv1 : ∀ x : BitVec 1, x = 0#1 ∨ x = 1#1 := by decide
             rcases bv1 (Sail.BitVec.extractLsb
               (t.regs.bank_BitVec_64 Bank_BitVec_64.SCR_EL3) 62 62) with hb | hb <;>
             cases h7 : t.regs.FeatureImpl[7] <;> simp_all (config := {decide := true}))

end IsaWitness.Std.Debug.Off
