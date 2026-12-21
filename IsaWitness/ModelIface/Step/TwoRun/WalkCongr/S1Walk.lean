/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Descriptor
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.S1Loops
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.LoopBodies
import IsaWitness.ModelIface.Step.Exception.Internal.Frames.S1WalkFrames
public import IsaWitness.ModelIface.Step.Kit.EvKnownI

/-!
# Walk Congruence (b) W5 — Stage-1 Walk Congruence

Ports `Leak/Walk/S1Walk.lean` to `WalkCongrOn WalkOff (AArch64_S1Walk ...)` for
single-run register congruence.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

namespace IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure
open IsaWitness.Std.UserView.Decode.CacheWalk
open IsaWitness.Std.Leak.WalkLoopBodies
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

theorem walkScopedFalseTlbE {ε α : Type} (next : Bool → SailME ε α)
    (h : WalkScopedE WalkOff (next false)) :
    WalkScopedE WalkOff
      ((liftM (ArmFull.readReg Register.__tlb_enabled : SailM Bool) : SailME ε Bool) >>= next) := by
  refine walkScopedECongr (n := next false) (fun _ _ => walkOff_transfer) (fun s off => ?_) h
  simp only [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk, EStateM.bind,
    liftM, monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map, EStateM.map, tlbOffRun off]

theorem walkScopedUnknownBoolSite {ε : Type} (site : Nat) :
    WalkScopedE WalkOff (do
      let label ← liftM (ArmFull.occLabel site)
      liftM (ArmFull.undefined_bool_at label ()) : SailME ε Bool) := by
  refine walkScopedBindE (walkScopedOccurrence _) fun label => ?_
  exact walkScopedLiftSnapshot (congrUnknownBool label) (S1WF.ArmFull.undefined_bool_at label ())

theorem walkScopedFaultValue (n : Nat) (fault : FaultRecord) :
    WalkScopedE WalkOff (do
      let address ← liftM (__UNKNOWN_AddressDescriptor ())
      let walk ← liftM (__UNKNOWN_TTWState ())
      let bits ← Sail.BitVec.castWidth <$> liftM (__UNKNOWN_bits n)
      pure (fault, address, walk, bits) :
        SailME (FaultRecord × AddressDescriptor × TTWState × BitVec n)
          (FaultRecord × AddressDescriptor × TTWState × BitVec n)) := by
  refine walkScopedBindE
    (walkScopedLiftSnapshot (by ev_known_i WalkCongrLeaf) (by ev_known_i S1WF)) fun _ => ?_
  refine walkScopedBindE
    (walkScopedLiftSnapshot (by ev_known_i WalkCongrLeaf) (by ev_known_i S1WF)) fun _ => ?_
  refine walkScopedBindE (walkScopedMapE _ (walkScopedLiftSnapshot
    (by ev_known_i WalkCongrLeaf) (by ev_known_i S1WF))) fun _ => ?_
  exact walkScopedPureE _

theorem congrS1Walk (f : FaultRecord) (params : S1TTWParams) (va : BitVec 64)
    (acc : AccessDescriptor) (n : Nat) :
    WalkCongrOn WalkOff (AArch64_S1Walk f params va .Regime_EL20 acc n) := by
  rw [show AArch64_S1Walk f params va .Regime_EL20 acc n = _ from
    funext (s1_source f params va .Regime_EL20 acc n)]
  apply walkScopedRunE
  refine walkScopedBindE (walkScopedUnknownBoolSite 1591) fun aarch64 => ?_
  refine walkScopedBindE (walkScopedUnknownBoolSite 1592) fun aligned => ?_
  refine walkScopedBindE ?_ fun tlbContext => ?_
  · refine walkScopedBindE (walkScopedOccurrence 1593) fun label => ?_
    exact walkScopedLiftSnapshot (by ev_known_i WalkCongrOracleLeaf) (by ev_known_i S1WF)
  refine walkScopedBindE ?_ fun tlbRecord => ?_
  · refine walkScopedBindE (walkScopedOccurrence 1594) fun label => ?_
    exact walkScopedLiftSnapshot (by ev_known_i WalkCongrLeaf) (by ev_known_i S1WF)
  apply walkScopedFalseTlbE
  simp only [Bool.false_eq_true, ite_false, pure_bind,
    show (Regime.Regime_EL20 == Regime.Regime_EL10) = false from rfl]
  refine walkScopedBindE ?_ fun epd => ?_
  · apply walkScopedIteE
    · intro _
      exact walkScopedBindE
        (walkScopedLiftSnapshot (by ev_known_i WalkCongrLeaf) (by ev_known_i S1WF))
        (fun _ => walkScopedPureE _)
    · exact fun _ => walkScopedPureE _
  apply walkScopedIteE
  · exact fun _ => walkScopedFaultValue _ _
  · intro _
    refine walkScopedBindE
      (walkScopedLiftSnapshot (by ev_known_i WalkCongrLeaf) (by ev_known_i S1WF))
      fun initial => ?_
    refine walkScopedBindE ?_ fun descriptor => ?_
    · refine walkScopedBindE (walkScopedOccurrence 1595) fun label => ?_
      exact walkScopedMapE _ (walkScopedLiftSnapshot (congrUnknownVector label _)
        (S1WF.ArmFull.undefined_bitvector_at label _))
    refine walkScopedBindE ?_ fun initialAddress => ?_
    · refine walkScopedBindE (walkScopedOccurrence 1596) fun label => ?_
      exact walkScopedLiftSnapshot (by ev_known_i WalkCongrOracleLeaf) (by ev_known_i S1WF)
    refine walkScopedBindE
      (walkScopedLiftSnapshot (by ev_known_i WalkCongrLeaf) (by ev_known_i S1WF))
      fun mecid => ?_
    refine walkScopedBindE
      (walkScopedLiftSnapshot (by ev_known_i WalkCongrLeaf) (by ev_known_i S1WF))
      fun enabled => ?_
    refine walkScopedBindE ?_ fun address => ?_
    · apply walkScopedIteE
      · intro _
        exact walkScopedBindE
          (walkScopedLiftSnapshot (by ev_known_i WalkCongrLeaf) (by ev_known_i S1WF))
          (fun _ => walkScopedPureE _)
      · exact fun _ => walkScopedPureE _
    refine walkScopedBindE ?_ fun kind => ?_
    · refine walkScopedBindE (walkScopedOccurrence 1597) fun label => ?_
      exact walkScopedLiftSnapshot (by ev_known_i WalkCongrLeaf) (by ev_known_i S1WF)
    refine walkScopedBindE
      (walkScopedLiftSnapshot (by ev_known_i WalkCongrLeaf) (by ev_known_i S1WF))
      fun entry => ?_
    refine walkScopedBindE
      (walkScopedLiftSnapshot (by ev_known_i WalkCongrLeaf) (by ev_known_i S1WF))
      fun badAddress => ?_
    apply walkScopedIteE
    · exact fun _ => walkScopedFaultValue _ _
    · intro _
      refine walkScopedBindE
        (walkScopedS1Table WalkOff params va .Regime_EL20 acc n initial 1048576 _
          (congrS1TableStep params va acc n initial)) fun final => ?_
      rcases final with ⟨_, _, descriptor, descType, fault, _, _, _, walkAddress, walk⟩
      simp only []
      refine walkScopedBindE
        (walkScopedLiftSnapshot (by ev_known_i WalkCongrLeaf) (by ev_known_i S1WF))
        fun oa => ?_
      refine walkScopedBindE ?_ fun contiguousFault => ?_
      · apply walkScopedIteE
        · exact fun _ =>
            walkScopedLiftSnapshot (by ev_known_i WalkCongrLeaf) (by ev_known_i S1WF)
        · exact fun _ => walkScopedPureE _
      refine walkScopedBindE ?_ fun finalFault => ?_
      · apply walkScopedIteE
        · exact fun _ => walkScopedPureE _
        · intro _
          refine walkScopedBindE ?_ fun blocks => ?_
          · apply walkScopedIteE
            · exact fun _ =>
                walkScopedLiftSnapshot (by ev_known_i WalkCongrLeaf) (by ev_known_i S1WF)
            · exact fun _ => walkScopedPureE _
          apply walkScopedIteE
          · exact fun _ => walkScopedPureE _
          · intro _
            refine walkScopedBindE (walkScopedAssertE _ _) fun _ => ?_
            refine walkScopedBindE
              (walkScopedLiftSnapshot (by ev_known_i WalkCongrLeaf) (by ev_known_i S1WF))
              fun amec => ?_
            apply walkScopedIteE
            · exact fun _ => walkScopedPureE _
            · intro _
              refine walkScopedBindE
                (walkScopedLiftSnapshot (by ev_known_i WalkCongrLeaf) (by ev_known_i S1WF))
                fun badOutput => ?_
              apply walkScopedIteE
              · exact fun _ => walkScopedPureE _
              · intro _
                refine walkScopedBindE ?_ (fun _ => walkScopedPureE _)
                apply walkScopedIteE
                · intro _
                  refine walkScopedBindE ?_ (fun _ => walkScopedPureE _)
                  apply walkScopedIteE
                  · intro _
                    exact walkScopedBindE (walkScopedLiftSnapshot
                      WalkCongrLeaf.impdefCacheMaintenanceAccessFlag (by ev_known_i S1WF))
                      (fun _ => walkScopedPureE _)
                  · exact fun _ => walkScopedPureE _
                · exact fun _ => walkScopedPureE _
      apply walkScopedIteE
      · exact fun _ => walkScopedFaultValue _ _
      · intro _
        rw [bind_assoc]
        apply walkScopedFalseTlbE
        simp only [Bool.false_and, Bool.false_eq_true, ite_false, pure_bind]
        exact walkScopedPureE _

end IsaWitness.ModelIface.Step.TwoRun.WalkCongr
