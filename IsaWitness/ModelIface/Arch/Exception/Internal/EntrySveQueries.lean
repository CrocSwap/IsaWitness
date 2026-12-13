/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
import IsaWitness.ModelIface.Arch.Exception.Internal.Irq
import IsaWitness.ModelIface.Core.Tools.NoUser
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame
import IsaWitness.ModelIface.Arch.Exception.Internal.PreEq

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! AArch64 FP and SVE enable queries used by exception entry from EL0. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime

namespace IsaWitness.Std.Exception
open IsaWitness.Std.Kit.StepRuntime

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false

theorem elUsingAbove_run (el : BitVec 2) (s : State)
    (no32 : noAArch32Above s.regs) (hne : el ≠ EL0) :
    ELUsingAArch32 el s = .ok false (elUsing el s).2 := by
  rw [elUsing_run el s hne, elUsing_false el s no32 hne]

private theorem hostQuery_ok (el : BitVec 2) (s : State) :
    ∃ b t, ELIsInHost el s = .ok b t ∧ t.regs = s.regs := by
  let u := (elUsing EL2 s).2
  have hMode : ELUsingAArch32 EL2 s = .ok (elUsing EL2 s).1 u := elUsing_run EL2 s (by decide)
  have hu : u.regs = s.regs := elUsing_regs EL2 s
  have hEn : EL2Enabled () u = .ok (el2Enabled u).1 (el2Enabled u).2 := el2Enabled_run u
  have he : (el2Enabled u).2.regs = s.regs := (el2Enabled_regs u).trans hu
  simp only [EL2] at hMode
  obtain rfl | rfl | rfl | rfl := bv2_cases el
  · exact ⟨_, _, elIsInHost0_run s, elIsInHost0_regs s⟩
  all_goals
    cases hv : featureAt s.regs .FEAT_VHE <;>
      cases mode : (elUsing (2#2) s).1 <;> cases en : (el2Enabled u).1 <;>
        simp (config := {decide := true}) [ELIsInHost, HaveVirtHostExt, feature_run, hv, bind,
            EStateM.bind, hMode,
          hEn, en, mode, pure_apply, PreSail.readReg_apply, hu, he, EL0, EL1, EL2, EL3]
  all_goals
    by_cases hE2H : _get_HCR_EL2_Type_E2H (s.regs.bank_BitVec_64 .HCR_EL2) = 1#1 <;>
      try simp [hE2H, he]


open IsaWitness.Std.Kit.Closure.UserOnly

private theorem currentHost_ok (s : State) : ∃ b t, IsInHost () s = .ok b t := by
  obtain ⟨b, t, eq, _⟩ := hostQuery_ok (Register.PSTATE.get s.regs).EL s
  exact ⟨b, t, by simp only [IsInHost, bind, EStateM.bind, PreSail.readReg_apply, eq]⟩

private theorem currentHost_safe : UserOnly (IsInHost ()) := ofAlwaysOk currentHost_ok
private theorem el2_safe : UserOnly (EL2Enabled ()) := ofAlwaysOk (fun s =>
    ⟨_, _, el2Enabled_run s⟩)
private theorem haveEl_safe (el : BitVec 2) : UserOnly (HaveEL el) :=
  ofAlwaysOk (fun s => ⟨_, _, IsaWitness.Std.Regime.haveEL_run el s⟩)

private theorem earlyIf {ε α : Type} (p : Prop) [Decidable p] {yes no : SailME ε α}
    (hYes : p → SafeME yes) (hNo : ¬p → SafeME no) : SafeME (if p then yes else no) := by
  by_cases h : p
  · rw [ite_eq_left h]
    exact hYes h
  · rw [ite_eq_right h]
    exact hNo h

private theorem elMode_safe (el : BitVec 2) (hne : el ≠ EL0) : UserOnly (ELUsingAArch32 el) :=
  ofAlwaysOk (fun s => ⟨_, _, elUsing_run el s hne⟩)

local macro "entry_early_safe" : tactic => `(tactic|
  (repeat' (first
    | with_reducible exact liftEarly _ currentHost_safe
    | with_reducible exact liftEarly _ el2_safe
    | with_reducible exact liftEarly _ (haveEl_safe _)
    | with_reducible exact liftEarly _ (elMode_safe _ (by assumption))
    | with_reducible exact liftEarly _ (ofAlwaysOk (fun s =>
        ⟨_, _, isFeatureImplemented_query _ s⟩))
    | with_reducible exact liftEarly _ (ofAlwaysOk (fun s => ⟨_, _, occLabel_run _ s⟩))
    | with_reducible exact liftEarly _ (ofAlwaysOk (fun s => ⟨_, _, rfl⟩))
    | with_reducible exact pureEarly _
    | with_reducible exact throwEarly _
    | with_reducible refine bindEarly ?_ (fun _ => ?_)
    | with_reducible refine earlyIf _ (fun _ => ?_) (fun _ => ?_)
    | split)))

private theorem fpEnabled_safe (el : BitVec 2) : UserOnly (AArch64_IsFPEnabled el) := by
  unfold AArch64_IsFPEnabled
  apply runUserSME
  simp only [HaveVirtHostExt]
  entry_early_safe

private theorem originalSve_safe (el : BitVec 2) (hne : el ≠ EL0) : UserOnly (IsOriginalSVEEnabled
    el) := by
  unfold IsOriginalSVEEnabled
  apply runUserSME
  simp only [HaveVirtHostExt]
  entry_early_safe

source_no_user fpEnabled_noUser : fun (el : BitVec 2) => AArch64_IsFPEnabled el
source_no_user sveEnabled_noUser : fun (el : BitVec 2) => IsOriginalSVEEnabled el

theorem fpEnabled_ok (el : BitVec 2) (s : State)
    (h0 : s.regs.PSTATE.EL = EL0) (no0 : featureAt s.regs .FEAT_AA32EL0 = false)
    (no32 : noAArch32Above s.regs) (aa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    ∃ b t, IsFPEnabled el s = .ok b t := by
  have hMode : ∃ u, ELUsingAArch32 el s = .ok false u := by
    by_cases he : el = EL0
    · rw [he, VectorEnable.el0Mode_run s h0 no32 aa64]
      exact ⟨BtiStep.bumpsState (VectorEnable.el0Sites s.regs) s, by
          simp [VectorEnable.el0A32, no0]⟩
    · exact ⟨_, elUsingAbove_run el s no32 he⟩
  obtain ⟨u, hu⟩ := hMode
  obtain ⟨b, v, hv⟩ := ok_of_userOnly_of_noUser (fpEnabled_safe el) (fpEnabled_noUser el u)
  exact ⟨b, v, by simp [IsFPEnabled, bind, EStateM.bind, hu, hv]⟩

theorem sveEnabled_ok (el : BitVec 2) (s : State)
    (h0 : s.regs.PSTATE.EL = EL0) (noSme : featureAt s.regs .FEAT_SME = false)
    (no32 : noAArch32Above s.regs) (aa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    ∃ b t, IsSVEEnabled el s = .ok b t := by
  cases sve : featureAt s.regs .FEAT_SVE
  · exact ⟨false, s, by simp [IsSVEEnabled, HaveSME, HaveSVE, feature_run, noSme, sve, bind,
                          EStateM.bind, pure_apply]⟩
  · have hOriginal : ∃ b t, IsOriginalSVEEnabled el s = .ok b t := by
      by_cases h : el = EL0
      · rw [h]
        exact ⟨_, _, VectorEnable.isOriginalSVEEnabled_run s h0 no32 aa64⟩
      · exact ok_of_userOnly_of_noUser (originalSve_safe el h) (sveEnabled_noUser el s)
    obtain ⟨b, t, hr⟩ := hOriginal
    exact ⟨b, t, by simp [IsSVEEnabled, HaveSME, HaveSVE, feature_run, noSme, sve, bind,
                      EStateM.bind, pure_apply, hr]⟩


open IsaWitness.Std.Kit.Core.ObservationFrame

source_projection_frame fpEnabled_regs : (fun (el : BitVec 2) => IsFPEnabled el) using (fun s :
    State => s.regs)

end IsaWitness.Std.Exception
end

