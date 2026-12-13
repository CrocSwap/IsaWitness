/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.AbortSyndromeRuns
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.TopAddr
public import IsaWitness.ModelIface.Arch.Translate.Internal.PropsFault

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hIgp : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail ArmFull ArmFull.Functions IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Exception

set_option autoImplicit false

/-- The actual returned descriptor supplies the abort's fault shape.
The translation alternatives determine the code and level. The model's
stage-1 and granule-protection fields come from its returned record. -/
theorem translateAddress_with_fault_shape {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c :
    Cfg}
    (scope : InScope s va acc c) (aligned : Bool) (size : Int) :
    Runs (AArch64_TranslateAddress va acc aligned size) s (fun ad u =>
      let result := translate c (memOf s) (accessOf acc aligned) va
      ∃ alt ∈ result.alts, ∃ events,
        Agrees s va acc c alt.outcome ad ∧
        FrameUpd c.ee (leafBase acc result s) u events alt.update ∧
        memAccesses events = accessesOf result alt.update ∧
        (IsFault ad = true → TranslationFaultShape ad.fault ∧ ad.fault.access = acc)) := by
  refine (translateAddress_with_fault_fields scope scope.kind aligned size).mono fun ad _ post => ?_
  obtain ⟨alt, member, events, agree, frame, accesses, fields⟩ := post
  refine ⟨alt, member, events, agree, frame, accesses, ?_⟩
  intro fault
  cases chosen : alt.outcome with
  | ok pa attrs ng gp =>
    rw [chosen] at agree
    simp only [Agrees] at agree
    simp only [IsFault, agree.2.1] at fault
    cases fault
  | fault kind level =>
    rw [chosen] at agree
    simp only [Agrees] at agree
    obtain ⟨stage, gpc⟩ := fields kind level chosen
    have levelBound := translate_fault_level_bound c (memOf s) (accessOf acc aligned) va alt kind
        level member chosen
    refine ⟨⟨?_, ?_, ?_, stage, gpc, ?_⟩, agree.2.2.2⟩
    · rw [agree.2.1]
      cases kind <;> simp [FaultKind.code]
    · rw [agree.2.2.1]
      omega
    · rw [agree.2.2.1]
      omega
    · rw [agree.2.2.2]
      exact scope.plain.2.2.2.1

/-- A successful model execution of the translator can return an architectural
fault. Its actual record is ready for the abort syndrome and routing lemmas. -/
theorem translationFaultShape_of_translateAddress {s u : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} {ad : AddressDescriptor} {aligned : Bool} {size : Int}
    (scope : InScope s va acc c)
    (runEq : AArch64_TranslateAddress va acc aligned size s = .ok ad u)
    (fault : IsFault ad = true) : TranslationFaultShape ad.fault ∧ ad.fault.access = acc := by
  obtain ⟨actual, t, sourceEq, alt, member, events, agree, frame, accesses, shape⟩ :=
    translateAddress_with_fault_shape scope aligned size
  rw [runEq] at sourceEq
  obtain ⟨same, _⟩ := EStateM.Result.ok.inj sourceEq
  subst actual
  exact shape fault


end IsaWitness.Std.Exception
