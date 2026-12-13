/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Pair
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.S1Loops
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.S1WalkQueries
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Oracle
import IsaWitness.ModelIface.Step.Exception.Internal.Frames.S1WalkFrames
public import IsaWitness.ModelIface.Step.Shims

/-! Paired successful execution of the native EL20 stage-one walk. -/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure
open IsaWitness.Std.UserView.Decode.CacheWalk
open IsaWitness.Std.Translate.Loop.WalkLoopBodies IsaWitness.Std.Translate.Loop.WalkLoopLaws
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

private theorem scopedFalseTlbE {ε α : Type} (next : Bool → SailME ε α)
    (h : ScopedE WalkOff (next false)) :
    ScopedE WalkOff
      ((liftM (ArmFull.readReg Register.__tlb_enabled : SailM Bool) : SailME ε Bool) >>= next) := by
  refine scopedECongr (n := next false) (fun s off => ?_) h
  simp only [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk, EStateM.bind,
    liftM, monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map, EStateM.map, tlbOffRun off]

private theorem scopedUnknownBoolSite {ε : Type} (site : Nat) :
    ScopedE WalkOff (do
      let label ← liftM (ArmFull.occLabel site)
      liftM (ArmFull.undefined_bool_at label ()) : SailME ε Bool) := by
  refine scopedBindE (scopedOccurrence _) fun label => ?_
  exact scopedLiftSnapshot (checkedUnknownBool label) (S1WF.ArmFull.undefined_bool_at label ())

private theorem scopedFaultValue (n : Nat) (fault : FaultRecord) :
    ScopedE WalkOff (do
      let address ← liftM (__UNKNOWN_AddressDescriptor ())
      let walk ← liftM (__UNKNOWN_TTWState ())
      let bits ← Sail.BitVec.castWidth <$> liftM (__UNKNOWN_bits n)
      pure (fault, address, walk, bits) :
        SailME (FaultRecord × AddressDescriptor × TTWState × BitVec n)
          (FaultRecord × AddressDescriptor × TTWState × BitVec n)) := by
  refine scopedBindE (scopedLiftSnapshot (by ev_known C6WalkQueryLeaf) (by ev_known S1WF)) fun _ =>
      ?_
  refine scopedBindE (scopedLiftSnapshot (by ev_known C6WalkQueryLeaf) (by ev_known S1WF)) fun _ =>
      ?_
  refine scopedBindE (scopedMapE _ (scopedLiftSnapshot
    (by ev_known C6WalkQueryLeaf) (by ev_known S1WF))) fun _ => ?_
  exact scopedPureE _

theorem checkedS1Walk (f : FaultRecord) (params : S1TTWParams) (va : BitVec 64)
    (acc : AccessDescriptor) (n : Nat) :
    ScopedChecked WalkOff (AArch64_S1Walk f params va .Regime_EL20 acc n) := by
  rw [show AArch64_S1Walk f params va .Regime_EL20 acc n = _ from
    funext (s1_source f params va .Regime_EL20 acc n)]
  apply scopedRunE
  refine scopedBindE (scopedUnknownBoolSite 1591) fun aarch64 => ?_
  refine scopedBindE (scopedUnknownBoolSite 1592) fun aligned => ?_
  refine scopedBindE ?_ fun tlbContext => ?_
  · refine scopedBindE (scopedOccurrence 1593) fun label => ?_
    exact scopedLiftSnapshot (by ev_known C6WalkOracleLeaf) (by ev_known S1WF)
  refine scopedBindE ?_ fun tlbRecord => ?_
  · refine scopedBindE (scopedOccurrence 1594) fun label => ?_
    exact scopedLiftSnapshot (by ev_known C6WalkQueryLeaf) (by ev_known S1WF)
  apply scopedFalseTlbE
  simp only [Bool.false_eq_true, ite_false, pure_bind, show
    (Regime.Regime_EL20 == Regime.Regime_EL10) = false from rfl]
  refine scopedBindE ?_ fun epd => ?_
  · apply scopedIteE
    · intro _
      exact scopedBindE (scopedLiftSnapshot (by ev_known C6WalkQueryLeaf) (by ev_known S1WF))
        (fun _ => scopedPureE _)
    · exact fun _ => scopedPureE _
  apply scopedIteE
  · exact fun _ => scopedFaultValue _ _
  · intro _
    refine scopedBindE (scopedLiftSnapshot (by ev_known C6WalkQueryLeaf) (by ev_known S1WF)) fun
        initial => ?_
    refine scopedBindE ?_ fun descriptor => ?_
    · refine scopedBindE (scopedOccurrence 1595) fun label => ?_
      exact scopedMapE _ (scopedLiftSnapshot (checkedUnknownVector label _)
        (S1WF.ArmFull.undefined_bitvector_at label _))
    refine scopedBindE ?_ fun initialAddress => ?_
    · refine scopedBindE (scopedOccurrence 1596) fun label => ?_
      exact scopedLiftSnapshot (by ev_known C6WalkOracleLeaf) (by ev_known S1WF)
    refine scopedBindE (scopedLiftSnapshot (by ev_known C6WalkQueryLeaf) (by ev_known S1WF)) fun
        mecid => ?_
    refine scopedBindE (scopedLiftSnapshot (by ev_known C6WalkQueryLeaf) (by ev_known S1WF)) fun
        enabled => ?_
    refine scopedBindE ?_ fun address => ?_
    · apply scopedIteE
      · intro _
        exact scopedBindE (scopedLiftSnapshot (by ev_known C6WalkQueryLeaf) (by ev_known S1WF))
          (fun _ => scopedPureE _)
      · exact fun _ => scopedPureE _
    refine scopedBindE ?_ fun kind => ?_
    · refine scopedBindE (scopedOccurrence 1597) fun label => ?_
      exact scopedLiftSnapshot (by ev_known C6WalkQueryLeaf) (by ev_known S1WF)
    refine scopedBindE (scopedLiftSnapshot (by ev_known C6WalkQueryLeaf) (by ev_known S1WF)) fun
        entry => ?_
    refine scopedBindE (scopedLiftSnapshot (by ev_known C6WalkQueryLeaf) (by ev_known S1WF)) fun
        badAddress => ?_
    apply scopedIteE
    · exact fun _ => scopedFaultValue _ _
    · intro _
      refine scopedBindE
        (scopedS1Table WalkOff params va .Regime_EL20 acc n initial 1048576 _
          (checkedS1TableStep params va acc n initial)) fun final => ?_
      rcases final with ⟨_, _, descriptor, descType, fault, _, _, _, walkAddress, walk⟩
      simp only []
      refine scopedBindE (scopedLiftSnapshot (by ev_known C6WalkQueryLeaf) (by ev_known S1WF)) fun
          oa => ?_
      refine scopedBindE ?_ fun contiguousFault => ?_
      · apply scopedIteE
        · exact fun _ => scopedLiftSnapshot (by ev_known C6WalkQueryLeaf) (by ev_known S1WF)
        · exact fun _ => scopedPureE _
      refine scopedBindE ?_ fun finalFault => ?_
      · apply scopedIteE
        · exact fun _ => scopedPureE _
        · intro _
          refine scopedBindE ?_ fun blocks => ?_
          · apply scopedIteE
            · exact fun _ => scopedLiftSnapshot (by ev_known C6WalkQueryLeaf) (by ev_known S1WF)
            · exact fun _ => scopedPureE _
          apply scopedIteE
          · exact fun _ => scopedPureE _
          · intro _
            refine scopedBindE (scopedAssertE _ _) fun _ => ?_
            refine scopedBindE (scopedLiftSnapshot (by ev_known C6WalkQueryLeaf) (by ev_known S1WF))
                fun amec => ?_
            apply scopedIteE
            · exact fun _ => scopedPureE _
            · intro _
              refine scopedBindE
                  (scopedLiftSnapshot (by ev_known C6WalkQueryLeaf) (by ev_known S1WF)) fun
                      badOutput => ?_
              apply scopedIteE
              · exact fun _ => scopedPureE _
              · intro _
                refine scopedBindE ?_ (fun _ => scopedPureE _)
                apply scopedIteE
                · intro _
                  refine scopedBindE ?_ (fun _ => scopedPureE _)
                  apply scopedIteE
                  · intro _
                    exact scopedBindE (scopedLiftSnapshot
                      C6WalkQueryLeaf.impdefCacheMaintenanceAccessFlag (by ev_known S1WF))
                      (fun _ => scopedPureE _)
                  · exact fun _ => scopedPureE _
                · exact fun _ => scopedPureE _
      apply scopedIteE
      · exact fun _ => scopedFaultValue _ _
      · intro _
        rw [bind_assoc]
        apply scopedFalseTlbE
        simp only [Bool.false_and, Bool.false_eq_true, ite_false, pure_bind]
        exact scopedPureE _
end
