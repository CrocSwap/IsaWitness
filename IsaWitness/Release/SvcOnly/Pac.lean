/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.Guards
public import IsaWitness.ModelIface.Step.Export.UserTrapLeads
public import IsaWitness.ModelIface.Arch.Export.S3PacWpDet
public import IsaWitness.ModelIface.Step.Export.UserPacEntry
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import IsaWitness.Release.Export.UserPacFailProjection
public import IsaWitness.ModelIface.Step.Export.UserPacCheck
public import IsaWitness.ModelIface.Step.Export.C2
public import IsaWitness.Release.Export.Proof.Effects.FaultRunFacts
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
public import IsaWitness.ModelIface.Arch.Export.ArchFacts

@[expose] public section
open IsaWitness.Release.Export.Proof.Effects (TakenRegs)
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.Release.Export.UserEntry
open IsaWitness.ModelIface.Step.S3DcVa IsaWitness.ModelIface.Step.S3Pac
open IsaWitness.Release.Export.Proof.Faults IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects
open IsaWitness.Cycle.Proof.User IsaWitness.Release.Export.Proof
noncomputable section
open IsaWitness.Std.Regime
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release

open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.InstructionFacts
open IsaWitness.Release.Export.Faults
namespace IsaWitness.Release.Export.SvcOnly
local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
set_option autoImplicit false

set_option synthInstance.maxHeartbeats 200000 in
private theorem modelFacts : IsaWitness.ModelIface.ModelFacts.ForArch := inferInstance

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

theorem pac_nonSvc {W : Footprint} {sX u : State}
    (hC : GapCtx fullInventory W sX) (hWd : W.Pairwise Exception.Disj)
    (hRC : Loc.field .RC ∈ W) (hi : ExecInvW W sX u) (op : PacOp) :
    RunOK2 (ExecInvW W sX) (ExecW sX) NonSvcExit ((Call.pac op).run u) := by
  have facts := s3V2Facts_of_remaining fullInstance rfl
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
  refine runOK2_map (I := Track W sX (fun _ => True)) (J := ExecW sX) (E := NonSvcExit)
    (runOK2_of_stepOK ?_) (fun _ h => h.1) (fun _ h => h) (fun _ h => h)
  refine pacTracked (P := fun _ => True) IsaWitness.Export.C2.cfgAtControlLocal hB hM hWd
    ⟨hi, trivial⟩ hRC (fun _ _ _ _ => trivial) ?_ ?_ op
  · intro s el ht route
    have ready := ht.1.1.1.1
    have avail : haveEL s.regs el = true := by
      rcases route with ⟨rfl, en⟩ | ⟨rfl, _⟩
      · exact availableEL2 en
      · exact ready.2.2.1
    have upper : el ≠ EL0 := by rcases route with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    obtain ⟨next, mid, ⟨rec, ty, pa, rfl⟩, same, lead⟩ :=
      Decode.pacTrap_handoff el s ready.1.user.el0 upper avail
    obtain ⟨t, run, h⟩ := guard_nonSvc ready ht.1.1.1.2.1 same
      (.inr (route.imp id And.left)) (rec := rec)
      (by rw [ty, IsaWitness.Std.Exception.entryLivenessKind_iff]; simp)
      (by rw [ty]; intro h; cases h) (by rw [ty]; intro h; cases h)
      (by rw [ty]; intro h; cases h) pa
    exact ⟨t, lead.trans run, h⟩
  · intro s ht code
    have ready := ht.1.1.1.1
    let el := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
    have levels : el = EL1 ∨ el = EL2 := by
      unfold el; rw [IsaWitness.Std.Exception.undefTarget_eq (hMF := modelFacts)]; split <;> simp
    have route : el = 1#2 ∨ el = 2#2 ∧ SimdAccess.el2At s.regs = true := by
      refine levels.imp_right (fun h => ⟨h, ?_⟩)
      have en := IsaWitness.Std.Exception.undefTarget_el2 (hMF := modelFacts) _ _ h
      rw [IsaWitness.Std.SimdAccess.el2EnabledSites s ready.1.user.noAArch32Above
        ready.1.user.aa64el0] at en
      exact en
    exact routed_nonSvc ready ht.1.1.1.2.1 route (kind := .Exception_PACFail)
      (by simp [EntryReportKind]) (by intro h; cases h) (by intro h; cases h)
      (by intro h; cases h) (Decode.pacFail_handoff code s ready.1.user)

theorem pac_nonSvcCalls {W : Footprint} {x : State} (ctx : GapCtx fullInventory W x)
    (dis : W.Pairwise Exception.Disj) (rc : Loc.field .RC ∈ W) :
    NonSvcCalls W [.pac] x := by
  intro α a u hk hi _
  cases a with
  | pac op =>
    have key := pac_nonSvc ctx dis rc hi op
    exact ⟨fun _ => key, fun _ => runOK2_execInvW_to_execW key⟩
  | mem op => cases op <;> simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hk
  | _ => simp [Call.kind] at hk

end IsaWitness.Release.Export.SvcOnly
