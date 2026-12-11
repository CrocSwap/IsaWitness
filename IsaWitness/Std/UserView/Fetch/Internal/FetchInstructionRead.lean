/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Fetch.Internal.FetchFaultOutcome
public import IsaWitness.Std.UserView.Fetch.Internal.FetchPhysicalFrame
import all IsaWitness.Std.UserView.Fetch.Internal.FetchReadGuards
import all IsaWitness.Std.UserView.Fetch.Internal.FetchTranslateObservation
import all IsaWitness.Std.UserView.Fetch.Internal.FetchOutcome
import all IsaWitness.Std.UserView.Fetch.Internal.FetchFaultOutcome
import all IsaWitness.Std.Arch.Exception.Internal.EntryInterruptLevel
import all IsaWitness.Std.UserView.DecodeEL0.CacheWalkPhysicalNoUser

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

private theorem descriptorReadGuards (address : AddressDescriptor) (acc : AccessDescriptor) (s : State) :
    FetchOutcome s
      ((fun (ret : PhysMemRetStatus × BitVec 32) => (ret.1, (Sail.BitVec.castWidth ret.2 : BitVec 32))) <$>
        PhysMemRead address 4 acc none)
      (fun _ => True) := by
  apply fetchOutcomeMap
  exact fetchOutcomeOfSteady (fetchSteadyNoUser s _ (physicalRead_snapshot address 4 acc none)
    (physicalRead_noUser address 4 acc none))

private theorem outcome_of_same_guards {s t : State} (same : fetchGuards t = fetchGuards s)
    (idle : Register.SPESampleInFlight.get s.regs = false) :
    Register.SPESampleInFlight.get t.regs = false :=
  (congrArg (fun view => view.2.2.2) same).trans idle

private theorem instructionReadOutcome {s : State} (va : BitVec 64) (acc : AccessDescriptor)
    (tags : acc.tagchecked = false)
    (txAccess : acc.transactional = false) (ready : ReadyAt s)
    (profilingIdle : Register.SPESampleInFlight.get s.regs = false)
    (translate : ∀ before, fetchGuards before = fetchGuards s →
      FetchSteady before (AArch64_TranslateAddress va acc true 4) (fun _ => True)) :
    FetchOutcome s (AArch64_MemSingle_read va 4 acc true) (fun _ => True) := by
  unfold AArch64_MemSingle_read AArch64_MemSingle_read__1
  apply fetchOutcomeMap
  refine fetchOutcomeBind (fetchAssert s _ _) fun _ a ha _ => ?_
  refine fetchOutcomeBind (outcome_of_frameOk a
    (FrameOk.bind (FrameOk.occ 1631) fun label =>
      FrameOk.map (Sail.BitVec.castWidth (m := 32)) (FrameOk.undefBvAt label 32)))
    fun _ b hb _ => ?_
  have lseRead : HaveLSE2Ext () b = .ok (featureAt b.regs .FEAT_LSE2) b := feature_run _ _
  refine fetchOutcomeBind (fetchOutcomeFromRun (p := fun _ => True) lseRead rfl trivial)
    fun lse c hc _ => ?_
  have earlyGuard : FetchOutcome c
      (if lse then do
        let aligned ← AllInAlignedQuantity va 4 16
        ArmFull.assert aligned "sail-inputs/03-v8_base.sail:27991.54-27991.55"
      else ArmFull.assert (IsAligned__1 va 4) "sail-inputs/03-v8_base.sail:27993.42-27993.43")
      (fun _ => True) := by
    cases lse
    · exact fetchAssert c _ _
    · have quantity : ∃ v, AllInAlignedQuantity va 4 16 c = .ok v c := ⟨_, rfl⟩
      obtain ⟨v, evaluated⟩ := quantity
      refine fetchOutcomeBind (fetchOutcomeFromRun (p := fun _ => True) evaluated rfl trivial)
        fun _ cut _ _ => fetchAssert cut _ _
  refine fetchOutcomeIf earlyGuard fun _ d hd _ => ?_
  · have dFrame := hd.trans (hc.trans (hb.trans ha))
    have tagRun : (do let enabled ← HaveMTE2Ext (); pure (enabled && acc.tagchecked) : SailM Bool) d =
        .ok false d := by
      rw [IsaWitness.Std.Regime.bind_okS (show HaveMTE2Ext () d =
        .ok (featureAt d.regs .FEAT_MTE2) d from feature_run _ _)]
      simp [tags, pure, EStateM.pure]
    refine fetchOutcomeBind (fetchOutcomeFromRun (p := fun value => value = false) tagRun rfl rfl)
      fun hasTags e he noTags => ?_
    subst hasTags
    simp only [Bool.false_eq_true, ite_false, pure_bind]
    have eFrame := he.trans dFrame
    refine fetchOutcomeBind (fetchOutcomeOfSteady (translate e eFrame)) fun addr f hf _ => ?_
    have fFrame := hf.trans eFrame
    refine fetchOutcomeConditionalUnit ?_ fun g hg => ?_
    · intro _
      exact readFaultOutcome (noActiveReady_of_fetchGuards fFrame ready) va addr.fault
    · have tmeRead : HaveTME () g = .ok (featureAt g.regs .FEAT_TME) g := feature_run _ _
      refine fetchOutcomeBind (fetchOutcomeFromRun (p := fun _ => True) tmeRead rfl trivial)
        fun tme h hh _ => ?_
      have hFrame := hh.trans (hg.trans fFrame)
      simp only [txAccess, Bool.false_eq_true, ite_false, ite_self, pure_bind]
      have tagRun : (do let enabled ← HaveMTE2Ext (); pure (enabled && acc.tagchecked) : SailM Bool) h =
          .ok false h := by
        rw [IsaWitness.Std.Regime.bind_okS (show HaveMTE2Ext () h =
          .ok (featureAt h.regs .FEAT_MTE2) h from feature_run _ _)]
        simp [tags, pure, EStateM.pure]
      refine fetchOutcomeBind (fetchOutcomeFromRun (p := fun value => value = false) tagRun rfl rfl)
        fun hasTags preProfile hp noTags => ?_
      subst hasTags
      simp only [Bool.false_eq_true, ite_false]
      have profileFrame := hp.trans hFrame
      have idle := outcome_of_same_guards profileFrame profilingIdle
      have exactIdle : (readReg Register.SPESampleInFlight : SailM Bool) preProfile =
          .ok false preProfile := by
        change EStateM.Result.ok (Register.SPESampleInFlight.get preProfile.regs) preProfile = _
        rw [idle]
      refine fetchOutcomeBind (fetchOutcomeFromRun (p := fun value => value = false) exactIdle rfl rfl)
        fun inFlight preAtomic he flight => ?_
      subst inFlight
      simp only [Bool.false_eq_true, ite_false]
      refine fetchOutcomeBind (outcome_of_frameOk preAtomic
        (FrameOk.bind (FrameOk.occ 1632) fun label => FrameOk.undefBool label))
        fun _ atom ha _ => ?_
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, Bool.not_false, pure_bind, ite_self]
      refine fetchOutcomeBind (outcome_of_frameOk atom
        (FrameOk.bind (FrameOk.occ 1633) fun label => FrameOk.ofQuiet (Quiet.physMemRetStatus label)))
        fun _ physicalStart hm _ => ?_
      refine fetchOutcomeBind (descriptorReadGuards addr acc physicalStart) fun ret afterRead hr _ => ?_
      have readFrame := hr.trans (hm.trans (ha.trans (he.trans profileFrame)))
      refine fetchOutcomeConditionalUnit ?_ fun cut _ => ?_
      · intro _
        exact readExternalFaultOutcome (noActiveReady_of_fetchGuards readFrame ready) ret.1 addr acc
      · exact fetchOutcomePure cut _


end IsaWitness.Std.Exception
end
