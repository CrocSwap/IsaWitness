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
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.PmuCnt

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
set_option pilot.evalOpaqueCallees "ArmFull.Functions.CountPMUEvents" in
drive_interface icntw_native, icntw_eq, icntw_spec : fun (s : State) =>
  IncrementInstructionCounter 1 s

theorem restore_cntw (r : Regs) (z : BitVec 64) :
    Footprint.restore CycleAmbient r (Register.PMICNTR_EL0.set z r) = r := by footprint_frame_ext

theorem restore_copy_mem {fp : List Loc}
    (hp : fp.Pairwise (fun l l' => UserView.LocAlg.overlap l l' = false))
    {l : Loc} (hl : l ∈ fp) (a b r : Regs) :
    Footprint.restore fp a (l.copy b r) = Footprint.restore fp a r := by
  induction fp generalizing r with
  | nil => cases hl
  | cons l' fp ih =>
    obtain ⟨hl', hp'⟩ := List.pairwise_cons.mp hp
    rw [Exception.restore_cons, Exception.restore_cons]
    rcases List.mem_cons.mp hl with rfl | hm
    · rw [UserView.LocAlg.copy_dst]
    · rw [UserView.LocAlg.copy_comm l' l (hl' l hm)]
      exact ih hp' hm _

theorem restore_ovfs (r : Regs) (y : BitVec 64) :
    Footprint.restore CycleAmbient r (Register.PMOVSSET_EL0.set y r) = r := by
  have e : Register.PMOVSSET_EL0.set y r =
      (Loc.bBitVec_64 .PMOVSSET_EL0).copy (Register.PMOVSSET_EL0.set y r) r := by rfl
  rw [e, restore_copy_mem cycleAmbient_pairwise (by decide), Exception.restore_self]

theorem restore_ovfc (r : Regs) (x : BitVec 64) :
    Footprint.restore CycleAmbient r (Register.PMOVSCLR_EL0.set x r) = r := by
  have e : Register.PMOVSCLR_EL0.set x r =
      (Loc.bBitVec_64 .PMOVSCLR_EL0).copy (Register.PMOVSCLR_EL0.set x r) r := by rfl
  rw [e, restore_copy_mem cycleAmbient_pairwise (by decide), Exception.restore_self]

theorem restore_ovf (r : Regs) (x y z : BitVec 64) :
    Footprint.restore CycleAmbient r
      (Register.PMOVSCLR_EL0.set x
        (Register.PMOVSSET_EL0.set y (Register.PMICNTR_EL0.set z r))) = r :=
  restore_trans (restore_trans (restore_cntw r z) (restore_ovfs _ y)) (restore_ovfc _ x)

set_option maxHeartbeats 4000000 in
theorem icnt_quiet (t : State) (hf : PmuFacts t.regs) (h202 : t.regs.FeatureImpl[202] = true) :
    QRE (fun _ v => QuietAt t v) (IncrementInstructionCounter 1 t) := by
  rw [icntw_spec t]
  obtain ⟨b, u, hr, hu⟩ := cnt_regs t hf h202
  have hm := cnt_mem 32 t
  replace hr : CountPMUEvents INSTRUCTION_COUNTER_ID t = .ok b u := hr
  rw [show CountPMUEvents 32 t = .ok b u from hr] at hm
  unfold memOut at hm
  have hm1 := congrArg Prod.fst hm
  have hm2 := congrArg (fun x => x.2.1) hm
  have hm3 := congrArg (fun x => x.2.2) hm
  dsimp only at hm1 hm2 hm3
  rw [hr]
  apply qre_resume
  apply qre_ok
  try dsimp only
  apply qre_ok
  repeat' with_reducible apply quietAt_ite
  all_goals
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (try dsimp only) <;>
      first | exact hm1 | exact hm2 | exact hm3
            | (rw [hu]; first | with_reducible exact restore_ovf _ _ _ _
                              | with_reducible exact restore_cntw _ _
                              | with_reducible exact Exception.restore_self _ _)

end IsaWitness.Std.Debug.Off
