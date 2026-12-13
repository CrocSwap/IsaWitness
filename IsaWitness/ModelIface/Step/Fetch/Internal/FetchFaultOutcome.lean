/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Fetch.Internal.FetchOutcome
public import IsaWitness.ModelIface.Step.Fetch.Internal.FetchFaultRecordFrame
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.AbortEntryLevel
import IsaWitness.ModelIface.Step.Fetch.Internal.FetchReadGuards
import IsaWitness.ModelIface.Step.Fetch.Internal.FetchTranslateObservation
import IsaWitness.ModelIface.Step.Fetch.Internal.FetchOutcome
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryInterruptLevel
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryInterruptLevel
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.Kit.Tools.NoUser
open IsaWitness.Std.UserView.Decode.CacheWalk
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 4000000

source_no_return abortNeverReturns : fun va fault => AArch64_Abort va fault

private theorem fetchExternalSync (s : State) (fault : FaultRecord) :
    FetchOutcome s (IsExternalSyncAbort__1 fault) (fun _ => True) := by
  unfold IsExternalSyncAbort__1 IsExternalSyncAbort
  simp only [bind_assoc, pure_bind]
  refine fetchOutcomeBind (fetchAssert s _ _) fun _ checked _ _ => ?_
  exact fetchOutcomePure checked _

private theorem fetchExternalSyncChoice (s : State) (status : PhysMemRetStatus) (write : Bool)
    (addr : AddressDescriptor) (size : Int) (acc : AccessDescriptor) :
    FetchOutcome s (IsExternalAbortTakenSynchronously status write addr size acc) (fun _ => True) :=
      by
  unfold IsExternalAbortTakenSynchronously __UNKNOWN_boolean
  exact outcome_of_frameOk s (FrameOk.bind (FrameOk.occ _) FrameOk.undefBool)

private theorem readFaultOutcome {s : State} (ready : ReadyAt s) (va : BitVec 64)
    (fault : FaultRecord) :
    FetchOutcome s (AArch64_Abort va fault) (fun _ => True) :=
  fetchOutcomeOfEntry (abort_elevated va fault) ready (fun t actual =>
    False.elim (abortNeverReturns va fault s () t actual))

private theorem readExternalFaultOutcome {s : State} (ready : ReadyAt s)
    (result : PhysMemRetStatus) (address : AddressDescriptor) (acc : AccessDescriptor) :
    FetchOutcome s (HandleExternalReadAbort result address 4 acc) (fun _ => True) := by
  unfold HandleExternalReadAbort HandleExternalAbort HaveRASExt
  refine fetchOutcomeBind (p := fun _ => True) ?_ fun allowed checkStart hc _ => ?_
  · apply fetchOutcomeBranch
    · intro _
      exact fetchOutcomePure s true
    · intro _
      refine fetchOutcomeBind (fetchFeature s .FEAT_RAS) fun _ cut _ _ => ?_
      exact fetchOutcomePure cut _
  · refine fetchOutcomeBind (fetchAssert checkStart allowed _) fun _ faultStart hf _ => ?_
    refine fetchOutcomeBind (fetchOutcomeOfSteady (fetchSteadyNoUser faultStart _
      (noFaultFetch_frame acc) (noFaultData_noUser acc))) fun fault afterFault hFault _ => ?_
    refine fetchOutcomeBind (p := fun _ => True) ?_ fun isAsync afterAsync ha _ => ?_
    · refine fetchOutcomeBind (fetchExternalSync afterFault _) fun synchronous tested _ _ => ?_
      apply fetchOutcomeBranch
      · intro _
        refine fetchOutcomeBind (fetchExternalSyncChoice tested _ _ _ _ _)
          fun _ chosen _ _ => ?_
        exact fetchOutcomePure chosen _
      · intro _
        exact fetchOutcomePure tested false
    · refine fetchOutcomeBind (fetchFeature afterAsync .FEAT_RAS) fun _ afterRAS hRAS _ => ?_
      refine fetchOutcomeBind (fetchExternalSync afterRAS _) fun willEnter decided hDecision _ => ?_
      have present := noActiveReady_of_fetchGuards (hDecision.trans (hRAS.trans
        (ha.trans (hFault.trans (hf.trans hc))))) ready
      apply fetchOutcomeBranch
      · intro _
        refine fetchOutcomeBind (fetchModeA64 present) fun mode entered he a64 => ?_
        subst mode
        simp only [Bool.false_eq_true, ite_false]
        exact readFaultOutcome (noActiveReady_of_fetchGuards he present) _ _
      · intro _
        exact fetchOutcomePure decided ()


end IsaWitness.Std.Exception
end
