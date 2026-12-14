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
drive_interface pmuIdx_native, pmuIdx_eq, pmuIdx_spec : fun (s : State) (ev : BitVec 16) (idx : Int)
    (hrw : s.regs.PSTATE.nRW = 0#1) (hi0 : 0 ≤ idx) (hi : idx < 31) =>
  PMUEvent__2 ev 1 idx s

set_option maxHeartbeats 0 in
theorem pmu2_ok (u : State) (ev : BitVec 16) (idx : Int) (hf : PmuFacts u.regs) (hi0 : 0 ≤ idx)
    (hi : idx < 31) : QRE (fun _ _ => True) (PMUEvent__2 ev 1 idx u) := by
  rw [pmuIdx_spec u ev idx hf.rw hi0 hi]
  have h4 := hf.f4
  repeat' (first
    | apply qre_resume
    | (apply qre_dite <;> intro _) | (apply qre_ite <;> intro _)
    | (apply qre_ok; trivial))
  all_goals (exfalso; first | omega | (simp_all; done))

theorem pmu2_quiet (u : State) (ev : BitVec 16) (idx : Int) (hf : PmuFacts u.regs) (hi0 : 0 ≤ idx)
    (hi : idx < 31) : QRE (fun _ v => QuietAt u v ∧ PmuFacts v.regs) (PMUEvent__2 ev 1 idx u) := by
  obtain ⟨b, v, hr, -⟩ := pmu2_ok u ev idx hf hi0 hi
  have ha := pmu2_amb ev 1 idx u
  have hm := pmu2_mem ev 1 idx u
  have hc := pmu2_facts ev 1 idx u
  rw [hr] at ha hm hc
  exact ⟨b, v, hr, quietAt_of_frames ha hm, PmuFacts.congr hc hf⟩

end IsaWitness.Std.Debug.Off
