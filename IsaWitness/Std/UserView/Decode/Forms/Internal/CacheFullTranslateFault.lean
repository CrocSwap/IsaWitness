/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.DecodeEL0.CacheStageOneFault
import all IsaWitness.Std.UserView.DecodeEL0.CacheStageOneFault
import all IsaWitness.Std.UserView.Exception.Internal.Frames.CacheWalkFaultLoop
import all IsaWitness.Std.Arch.Exception.Internal.Frames.CacheWalkFaultFlow
import all IsaWitness.Std.Arch.Translate.Internal.L2.TopFull

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Exception

namespace IsaWitness.Std.UserView.Decode.CacheWalk
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

private theorem hostFullTranslate_post_of_stageOne (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool)
    (s : State) (normal : AddressDescriptor → Prop) (noFetch : (acc.acctype == .AccessType_IFETCH) = false)
    (regime : ∀ t, t.regs = s.regs → Runs (TranslationRegime acc.el) t
      (fun r u => r = .Regime_EL20 ∧ u.regs = t.regs))
    (stageOne : ∀ t, t.regs = s.regs → ∀ f,
      f.statuscode = .Fault_None → f.access = acc → f.secondstage = false → f.gpcf.gpf = .GPCF_None →
      ∀ pair done, AArch64_S1Translate f .Regime_EL20 va aligned acc t = .ok pair done →
        StageOnePostWith acc normal pair)
    (ad : AddressDescriptor) (u : State)
    (actual : AArch64_FullTranslate va acc aligned s = .ok ad u) :
    (IsFault ad = true →
      TranslationFaultShape ad.fault ∧ (ad.fault.access.acctype == .AccessType_IFETCH) = false) ∧
    (IsFault ad = false → normal ad) := by
  suffices h : OkAt (AArch64_FullTranslate va acc aligned) s (fun ret _ =>
      (IsFault ret = true →
        TranslationFaultShape ret.fault ∧ (ret.fault.access.acctype == .AccessType_IFETCH) = false) ∧
      (IsFault ret = false → normal ret)) from
    h ad u actual
  unfold AArch64_FullTranslate
  refine OkAt.bind (OkAt.ofRuns (Runs.frameOk (by frame_tac2) (fun _ _ frame => frame.1))) ?_
  intro _ t1 eq1
  refine OkAt.bind (OkAt.ofRuns (regime t1 eq1)) ?_
  rintro _ t2 ⟨rfl, eq2⟩
  have eq12 := eq2.trans eq1
  refine OkAt.bind (OkAt.ofRuns (Runs.regsQ (noFault1_fields_q acc s) eq12
    (fun _ _ frame fields => And.intro frame.1 fields))) ?_
  rintro f t3 ⟨eq3, none, access, s1, gpc⟩
  refine OkAt.bind (OkAt.ofRuns (Runs.frameOk (by frame_tac2) (fun _ _ frame => frame.1))) ?_
  intro _ t4 eq4
  refine OkAt.bind (p := fun pair _ => StageOnePostWith acc normal pair)
    (stageOne t4 (eq4.trans (eq3.trans eq12)) f none access s1 gpc) ?_
  rintro ⟨f, ipa⟩ t5 fields
  dsimp only
  by_cases status : f.statuscode = .Fault_None
  · simp only [status, show (Fault.Fault_None != Fault.Fault_None) = false from rfl,
      show (Regime.Regime_EL20 == .Regime_EL10) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, pure_bind]
    refine OkAt.skip fun _ _ => OkAt.skip fun _ _ => OkAt.pure ?_
    have clear := fields.1.1 status
    have tags := fields.2 status
    constructor
    · intro impossible
      rw [clear] at impossible
      cases impossible
    · exact fun _ => tags
  · have branch : (f.statuscode != Fault.Fault_None) = true := by
      generalize f.statuscode = code at status ⊢
      cases code <;> first | rfl | exact (status rfl).elim
    simp only [branch, ↓reduceIte]
    refine OkAt.ofRuns (Runs.regsQ (createFaulty_q va f t5) rfl fun _ _ _ same => ?_)
    obtain ⟨shape, fromInput⟩ := fields.1.2 status
    refine ⟨fun _ => ⟨same.symm ▸ shape, ?_⟩, ?_⟩
    · rw [same, fromInput]
      exact noFetch
    · intro impossible
      simp only [IsFault, same, branch] at impossible
      cases impossible

private theorem hostFullTranslate_of_stageOne (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool)
    (s : State) (noFetch : (acc.acctype == .AccessType_IFETCH) = false)
    (regime : ∀ t, t.regs = s.regs → Runs (TranslationRegime acc.el) t
      (fun r u => r = .Regime_EL20 ∧ u.regs = t.regs))
    (stageOne : ∀ t, t.regs = s.regs → ∀ f,
      f.statuscode = .Fault_None → f.access = acc → f.secondstage = false → f.gpcf.gpf = .GPCF_None →
      ∀ pair done, AArch64_S1Translate f .Regime_EL20 va aligned acc t = .ok pair done →
        HostStageOnePost acc pair)
    (ad : AddressDescriptor) (u : State)
    (actual : AArch64_FullTranslate va acc aligned s = .ok ad u)
    (fault : IsFault ad = true) :
    TranslationFaultShape ad.fault ∧ (ad.fault.access.acctype == .AccessType_IFETCH) = false := by
  refine (hostFullTranslate_post_of_stageOne va acc aligned s (fun _ => True) noFetch regime ?_
    ad u actual).1 fault
  intro t regs f none access second gpc pair done ran
  exact ⟨stageOne t regs f none access second gpc pair done ran, fun _ => True.intro⟩

/-- Specialize FullTranslate to the host walk and carry its returned fault to the data-abort encoder. -/
theorem hostFullTranslate_fault_of_walk (walkProof : HostWalkReturnedFault) (va : BitVec 64)
    (acc : AccessDescriptor) (aligned : Bool) (s : State) (off : WalkOff s)
    (noFetch : (acc.acctype == .AccessType_IFETCH) = false) (noLs64 : acc.ls64 = false)
    (regime : ∀ t, t.regs = s.regs → Runs (TranslationRegime acc.el) t
      (fun r u => r = .Regime_EL20 ∧ u.regs = t.regs))
    (setup : ∀ t, t.regs = s.regs → HostStageOneControls t va acc)
    (ad : AddressDescriptor) (u : State)
    (actual : AArch64_FullTranslate va acc aligned s = .ok ad u)
    (fault : IsFault ad = true) :
    TranslationFaultShape ad.fault ∧ (ad.fault.access.acctype == .AccessType_IFETCH) = false := by
  refine hostFullTranslate_of_stageOne va acc aligned s noFetch regime ?_ ad u actual fault
  intro t regs f none access _ gpc
  exact hostStageOne_fault_of_walk walkProof acc va aligned f t (setup t regs)
    (off.keep (snapRegs regs)) access none gpc noFetch noLs64


end IsaWitness.Std.UserView.Decode.CacheWalk
end
