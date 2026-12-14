/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6PacFailProjection
public import IsaWitness.ModelIface.Step.Export.L6PacCheck
public import IsaWitness.ModelIface.Step.Export.C2
public import IsaWitness.Cycle.Export.L6FaultRun

open IsaWitness.ModelIface.Step.S3DcVa IsaWitness.ModelIface.Step.S3Pac
open IsaWitness.Cycle.Proof.L6.L5B IsaWitness.Cycle.Proof.L6.L2
open IsaWitness.Cycle.Proof.L6
@[expose] public noncomputable section
open IsaWitness.Std.Regime
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release

namespace IsaWitness.Release.Export.L6Entry
set_option autoImplicit false

private theorem runOK2_of_stepOK {α : Type} {Is Iw E : State → Prop}
    {r : EStateM.Result (Sail.Error ArmFull.exception) State α}
    (h : StepOK Is Iw E r) : RunOK2 Is Iw E r := by
  cases r with
  | ok a t => exact h
  | error e t =>
    cases e with
    | User u =>
      obtain ⟨hAllow, hPost⟩ := h
      refine ⟨?_, hPost⟩
      simpa [AllowedExc] using hAllow
    | _ => exact h.elim

private theorem keepRC {r : Regs} (a b : Regs)
    (hr : Register.RC.set (Register.RC.get a) b = a)
    (h : Agree errorOrderUserLocs r a) : Agree errorOrderUserLocs r b := by
  let g : Regs → Regs := fun x => Register.RC.set (Register.RC.get b) x
  have fr : Footprint.Frames [.field .RC] g := fun x => by cases x; rfl
  have eq : g a = b := by
    change Register.RC.set (Register.RC.get b) a = b
    rw [← hr]
    generalize Register.RC.get a = c
    cases b
    rfl
  have dis : ∀ k ∈ errorOrderUserLocs, ∀ l ∈ ([.field .RC] : Footprint),
      LocAlg.overlap k l = false := by unfold errorOrderUserLocs; decide +kernel
  rw [← eq]
  exact fun k hk => LocAlg.agreeAt_trans (h k hk)
    (LocAlg.agreeAt_symm (LocAlg.frames_unchanged fr (dis k hk) a))

theorem pac_runOK2P
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.L6EntryVlow.Facts]
    [IsaWitness.ModelIface.Arch.L6EntryFlags.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Step.L6PacEntry.Facts]
    [IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    [IsaWitness.ModelIface.Arch.S3PacWpDet.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    {canon : InventoryWitnesses} [facts : IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
    {W : Footprint} {sX u : State}
    (hC : GapCtx canon W sX) (hWd : W.Pairwise Exception.Disj)
    (hRC : Loc.field .RC ∈ W) (hi : ExecInvP W sX u) (op : PacOp) :
    RunOK2 (ExecInvP W sX) (fun t => projRegs t = projRegs sX) (TakenRegs sX)
      ((Call.pac op).run u) := by
  obtain ⟨_, s0, _, _, _, _, _, H, hReach⟩ := hC.reach
  have hRI := facts.reachExec_execInv H hReach
  have hB : DataMemoryBacked sX := hRI.2.1
  have hM : featureAt sX.regs .FEAT_MTE4 = true → featureAt sX.regs .FEAT_PAuth2 = true := by
    intro h4
    have hfi : sX.regs.FeatureImpl = s0.regs.FeatureImpl := hRI.2.2.2
    have h4s : featureAt s0.regs .FEAT_MTE4 = true := by
      simpa only [featureAt, hfi] using h4
    have hP2s := H.mte4PAuth2 h4s
    simpa only [featureAt, hfi] using hP2s
  apply runOK2_of_stepOK
  refine pacTracked (P := Agree errorOrderUserLocs sX.regs)
    IsaWitness.Export.C2.cfgAtControlLocal hB hM hWd hi hRC keepRC ?_ ?_ op
  · intro t el ht route
    obtain ⟨out, run, ep, proj⟩ := L5C.pacTrap_projection ht.1.1.1
      (projRegs_of_execInvP ht) route
    exact ⟨out, run, fun _ => ⟨ep, proj⟩⟩
  · intro t ht code
    obtain ⟨out, run, ep, proj⟩ := pacFail_proj ht.1.1.1 (projRegs_of_execInvP ht) code
    exact ⟨out, run, fun _ => ⟨ep, proj⟩⟩

end IsaWitness.Release.Export.L6Entry
