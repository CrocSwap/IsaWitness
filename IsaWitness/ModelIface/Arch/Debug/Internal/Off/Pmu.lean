/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Debug.Defs.Off.Pmu
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.Base
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S10P01
public import IsaWitness.ModelIface.Arch.Exception.Internal.RestoreAlg
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopOk
public import IsaWitness.ModelIface.Core.Tools.FootprintProjection
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.PmuFrames
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.PmuCounter
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.PmuIcnt

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure.CS IsaWitness.Std.Kit.StepRuntime
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.Debug.Off
set_option maxRecDepth 100000

set_option maxHeartbeats 4000000 in
set_option pilot.evalCompositionalNative false in
set_option pilot.evalOpaqueCallees
  "ArmFull.Functions.SPEEvent,ArmFull.Functions.PMUEvent__2,\
ArmFull.Functions.IncrementInstructionCounter" in
drive_interface pmu_native, pmu_eq, pmu_spec : fun (s : State) (ev : BitVec 16) => PMUEvent ev s

set_option maxHeartbeats 4000000 in
theorem pmu_quiet (s : State) (h : Off s) (hu : UserCtx s) (ev : BitVec 16) :
    Quiet (PMUEvent ev) s () := by
  have hf := PmuFacts.of_userCtx hu
  have hi : s.regs.bank_Bool Bank_Bool.SPESampleInFlight = false := h.speIdle
  have hr := pmu_spec s ev
  simp only [hi, Bool.false_eq_true, ↓reduceIte] at hr
  refine quiet_of_qr hr (CsAuto.ArmFull.Functions.PMUEvent ev) ?_
  apply qr_of_qre_unit
  repeat' (first
    | with_reducible apply qre_resume_e
    | with_reducible apply qre_resume
    | (with_reducible apply qre_ite <;> intro hc)
    | (refine qre_loop (fun u => QuietAt s u ∧ PmuFacts u.regs) ⟨quietAt_refl s, hf⟩
         (fun i m v u hq => ?_) (fun b u hq => ?_)
       all_goals (try simp only [Membership.mem] at m)
       all_goals (try dsimp only at m)
       all_goals (try simp only [show (1:Int) > 0 from by decide, ite_true, Int.sub_zero,
         Int.emod_one, and_true] at m))
    | (with_reducible apply qre_ok; try dsimp only))
  all_goals try exact quietAt_refl s
  all_goals try exact hq.1
  all_goals try (refine qre_mono (pmu2_quiet u ev i hq.2 (by omega) (by have := hf.cnt; omega)) ?_
                 intro _ v hv; exact qre_ok ⟨quietAt_trans hq.1 hv.1, hv.2⟩)
  all_goals try (refine qre_mono (icnt_quiet u hq.2 ?_) (fun _ v hv => quietAt_trans hq.1 hv);
                 simp_all; done)
  all_goals try (refine qre_mono (icnt_quiet s hf ?_) (fun _ v hv => hv); simp_all; done)
  all_goals
    apply qre_resume
    apply qre_resume
    refine qre_loop (fun u => QuietAt s u ∧ PmuFacts u.regs) ⟨quietAt_refl s, hf⟩
      (fun i m v u hq => ?_) (fun b u hq => ?_)
    · simp only [Membership.mem] at m
      try dsimp only at m
      try simp only [show (1:Int) > 0 from by decide, ite_true, Int.emod_one, and_true] at m
      apply qre_resume
      refine qre_mono (pmu2_quiet u ev i hq.2 (by omega) (by have := hf.cnt; omega)) ?_
      intro _ v hv
      exact qre_ok ⟨quietAt_trans hq.1 hv.1, hv.2⟩
    · apply qre_ok
      try dsimp only
      apply qre_ite
      · intro hc
        exact qre_mono (icnt_quiet u hq.2 hc.2.1) (fun _ v hv => quietAt_trans hq.1 hv)
      · intro _
        exact qre_ok hq.1

end IsaWitness.Std.Debug.Off
