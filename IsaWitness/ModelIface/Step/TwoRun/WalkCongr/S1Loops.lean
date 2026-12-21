/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.Exception.Internal.Frames.S1WalkFrames
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Descriptor
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.LoopBodies
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.Descriptor
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.LoopBodies
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Core.FuelLoops
public import IsaWitness.ModelIface.Step.Kit.EvKnownI

/-!
# Walk Congruence (b) W4 — Stage-1 Descriptor Table & Retry Loops

Ports `Leak/Walk/S1Loops.lean` to `WalkScopedE WalkOff` for single-run register congruence.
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
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

theorem walkScopedUntilE {ε σ : Type} {scope : IsaWitness.Std.State → Prop}
    (fuel : Nat) (cond : σ → SailME ε Bool) (body : σ → SailME ε σ)
    (hcond : ∀ st, WalkScopedE scope (cond st))
    (hbody : ∀ st, WalkScopedE scope (body st)) (init : σ) :
    WalkScopedE scope (sailUntilFuelM fuel cond init body) := by
  induction fuel generalizing init with
  | zero =>
    unfold sailUntilFuelM
    refine ⟨⟨fun _ _ _ _ hr => ?_, fun _ _ _ _ _ _ _ hr _ => ?_⟩, fun _ hr => ?_⟩
    · simp only [ExceptT.run, ExceptT.mk, monadLift, MonadLift.monadLift, ExceptT.lift,
        Functor.map, EStateM.map, loopFuelExhausted, throw] at hr
      cases hr
    · simp only [ExceptT.run, ExceptT.mk, monadLift, MonadLift.monadLift, ExceptT.lift,
        Functor.map, EStateM.map, loopFuelExhausted, throw] at hr
      cases hr
    · simp only [ExceptT.run, ExceptT.mk, monadLift, MonadLift.monadLift, ExceptT.lift,
        Functor.map, EStateM.map, loopFuelExhausted, throw] at hr
      cases hr
  | succ k ih =>
    unfold sailUntilFuelM
    refine walkScopedBindE (hbody init) fun next => ?_
    refine walkScopedBindE (hcond next) fun stop => ?_
    apply walkScopedIteE
    · exact fun _ => walkScopedPureE next
    · exact fun _ => ih next

theorem walkScopedS1RetryCondition (scope : State → Prop) (n : Nat) (state : S1Retry n) :
    WalkScopedE scope (s1_loop0_condition n state) := by
  rcases state with ⟨aligned, address, old, descType, fault, new, aarch64, s2Fault, skl, walk⟩
  exact walkScopedPureE (new == old)

theorem walkScopedS1TableCondition (scope : State → Prop) (n : Nat) (state : S1Table n) :
    WalkScopedE scope (s1_loop1_condition n state) := by
  rcases state with ⟨aligned, address, desc, descType, fault, aarch64, s2mro, skl, addrDesc, walk⟩
  exact walkScopedPureE (descType == DescriptorType.DescriptorType_Leaf)

theorem walkScopedS1Retry (scope : State → Prop) (params : S1TTWParams) (va : BitVec 64)
    (regime : Regime) (acc : AccessDescriptor) (n : Nat) (addr : FullAddress)
    (ad : AddressDescriptor) (walk : TTWState) (aligned : Bool) (fuel : Nat) (init : S1Retry n)
    (body : ∀ state, WalkScopedE scope
      (s1_loop0_body params va regime acc n addr ad walk aligned state)) :
    WalkScopedE scope (sailUntilFuelM fuel (s1_loop0_condition n) init
      (s1_loop0_body params va regime acc n addr ad walk aligned)) :=
  walkScopedUntilE fuel _ _ (walkScopedS1RetryCondition scope n) body init

theorem walkScopedS1Table (scope : State → Prop) (params : S1TTWParams) (va : BitVec 64)
    (regime : Regime) (acc : AccessDescriptor) (n : Nat) (walk : TTWState) (fuel : Nat)
    (init : S1Table n)
    (body : ∀ state, WalkScopedE scope (s1_loop1_body params va regime acc n walk state)) :
    WalkScopedE scope
      (sailUntilFuelM fuel (s1_loop1_condition n) init
        (s1_loop1_body params va regime acc n walk)) :=
  walkScopedUntilE fuel _ _ (walkScopedS1TableCondition scope n) body init

theorem walkScopedAssertE {ε : Type} (test : Bool) (msg : String) :
    WalkScopedE WalkOff (liftM (ArmFull.assert test msg : SailM Unit) : SailME ε Unit) :=
  walkScopedLiftE (congrToOn (congrAssert test msg)) (keepsAssert test msg)

theorem walkScopedOccurrence {ε : Type} (site : Nat) :
    WalkScopedE WalkOff (liftM (ArmFull.occLabel site) : SailME ε ChoiceLabel) :=
  walkScopedLiftSnapshot (congrOccLabel site) (S1WF.ArmFull.occLabel site)

theorem walkScopedReturnedFault {n : Nat} {α : Type} (fault : FaultRecord) (fallback : α) :
    WalkScopedE WalkOff (do
      let address ← liftM (__UNKNOWN_AddressDescriptor ())
      let walk ← liftM (__UNKNOWN_TTWState ())
      let bits ← Sail.BitVec.castWidth <$> liftM (__UNKNOWN_bits n)
      SailME.throw (fault, address, walk, bits)
      pure fallback : SailME (FaultRecord × AddressDescriptor × TTWState × BitVec n) α) := by
  refine walkScopedBindE
    (walkScopedLiftSnapshot (by ev_known_i WalkCongrLeaf) (by ev_known_i S1WF)) fun _ => ?_
  refine walkScopedBindE
    (walkScopedLiftSnapshot (by ev_known_i WalkCongrLeaf) (by ev_known_i S1WF)) fun _ => ?_
  refine walkScopedBindE (walkScopedMapE _ (walkScopedLiftSnapshot
    (by ev_known_i WalkCongrLeaf) (by ev_known_i S1WF))) fun _ => ?_
  exact walkScopedBindE (walkScopedEarlyE _) (fun _ => walkScopedPureE _)

theorem congrS1RetryStep (params : S1TTWParams) (va : BitVec 64) (acc : AccessDescriptor)
    (n : Nat) (table : FullAddress) (address : AddressDescriptor) (root : TTWState)
    (aligned : Bool) (values : S1Retry n) :
    WalkScopedE WalkOff
      (s1_loop0_body params va .Regime_EL20 acc n table address root aligned values) := by
  rcases values with ⟨a, oldAddress, desc, oldType, fault, newDesc, aarch64, s2fault, skl, state⟩
  unfold s1_loop0_body
  simp only []
  refine walkScopedBindE
    (walkScopedLiftSnapshot
      (WalkCongrLeaf.ArmFull.Functions.AArch64_DecodeDescriptorType _ _ _ _ _)
      (S1WF.ArmFull.Functions.AArch64_DecodeDescriptorType n _ _ _ _ _)) fun kind => ?_
  refine walkScopedBindE ?_ (fun data => ?_)
  · cases kind
    case DescriptorType_Table =>
      simp only []
      refine walkScopedBindE (walkScopedLiftSnapshot
        (WalkCongrLeaf.ArmFull.Functions.AArch64_S1NextWalkStateTable _ _ _ _ _)
        (S1WF.ArmFull.Functions.AArch64_S1NextWalkStateTable n _ _ _ _ _)) fun nextTable => ?_
      refine walkScopedBindE ?_ fun nextSkip => ?_
      · apply walkScopedIteE
        · intro _
          exact walkScopedBindE (walkScopedAssertE _ _) (fun _ => walkScopedPureE _)
        · exact fun _ => walkScopedPureE _
      refine walkScopedBindE
        (walkScopedLiftSnapshot (by ev_known_i WalkCongrLeaf) (by ev_known_i S1WF))
        fun nextEntry => ?_
      refine walkScopedBindE
        (walkScopedLiftSnapshot (by ev_known_i WalkCongrLeaf) (by ev_known_i S1WF))
        fun outOfRange => ?_
      refine walkScopedBindE ?_ (fun _ => walkScopedPureE _)
      apply walkScopedIteE
      · exact fun _ => walkScopedReturnedFault _ _
      · intro _
        refine walkScopedBindE ?_ fun updated => ?_
        · apply walkScopedIteE
          · intro _
            exact walkScopedBindE (walkScopedAssertE _ _) (fun _ => walkScopedPureE _)
          · exact fun _ => walkScopedPureE _
        refine walkScopedBindE ?_ fun blocked => ?_
        · apply walkScopedIteE
          · exact fun _ =>
              walkScopedLiftSnapshot (by ev_known_i WalkCongrLeaf) (by ev_known_i S1WF)
          · exact fun _ => walkScopedPureE _
        refine walkScopedBindE ?_ (fun _ => walkScopedPureE _)
        apply walkScopedIteE
        · exact fun _ => walkScopedReturnedFault _ _
        · exact fun _ => walkScopedPureE _
    case DescriptorType_Leaf =>
      simp only []
      exact walkScopedBindE (walkScopedLiftSnapshot
        (WalkCongrLeaf.ArmFull.Functions.AArch64_S1NextWalkStateLeaf _ _ _ _ _ _)
        (S1WF.ArmFull.Functions.AArch64_S1NextWalkStateLeaf n _ _ _ _ _ _))
        (fun _ => walkScopedPureE _)
    case DescriptorType_Invalid =>
      simp only []
      exact walkScopedReturnedFault _ _
  · rcases data with ⟨nextAddress, nextFault, nextDesc, nextSkl, nextState⟩
    simp only [show (Regime.Regime_EL20 == Regime.Regime_EL10) = false from rfl,
      Bool.false_eq_true, ite_false, pure_bind]
    refine walkScopedBindE ?_ (fun _ => walkScopedPureE _)
    apply walkScopedIteE
    · intro _
      refine walkScopedBindE ?_ fun _ => ?_
      · refine walkScopedBindE
          (walkScopedLiftSnapshot (congrOccLabel _) (S1WF.ArmFull.occLabel _)) fun label => ?_
        exact walkScopedLiftSnapshot (by ev_known_i WalkCongrOracleLeaf) (by ev_known_i S1WF)
      refine walkScopedBindE (walkScopedUpdateAccessDescriptor _) fun access => ?_
      refine walkScopedBindE (walkScopedAssertE _ _) fun _ => ?_
      refine walkScopedBindE (walkScopedSwapE _ _ _ _ _ _ _) fun result => ?_
      apply walkScopedIteE
      · intro _
        exact walkScopedBindE (walkScopedReturnedFault _ ()) (fun _ => walkScopedPureE _)
      · exact fun _ => walkScopedPureE _
    · exact fun _ => walkScopedPureE _

theorem congrS1TableStep (params : S1TTWParams) (va : BitVec 64) (acc : AccessDescriptor)
    (n : Nat) (root : TTWState) (values : S1Table n) :
    WalkScopedE WalkOff (s1_loop1_body params va .Regime_EL20 acc n root values) := by
  rcases values with ⟨aligned, addr, desc, kind, fault, aarch64, s2mro, skl, walkAddress, walk⟩
  unfold s1_loop1_body
  simp only [show (Regime.Regime_EL20 == Regime.Regime_EL10) = false from rfl,
    Bool.false_eq_true, ite_false, pure_bind]
  refine walkScopedBindE (walkScopedWalkAccessDescriptor _ _ _) fun access => ?_
  refine walkScopedBindE ?_ fun s2fault => ?_
  · refine walkScopedBindE (walkScopedOccurrence 1603) fun label => ?_
    exact walkScopedLiftSnapshot (by ev_known_i WalkCongrOracleLeaf) (by ev_known_i S1WF)
  refine walkScopedBindE ?_ fun _ => ?_
  · refine walkScopedBindE (walkScopedOccurrence 1604) fun label => ?_
    exact walkScopedLiftSnapshot (by ev_known_i WalkCongrOracleLeaf) (by ev_known_i S1WF)
  refine walkScopedBindE ?_ fun fetched => ?_
  · refine walkScopedBindE (walkScopedAssertE _ _) fun _ => ?_
    exact walkScopedBindE (walkScopedMapE _ (walkScopedFetchE _ _ _ _ _ _))
      fun _ => walkScopedPureE _
  rcases fetched with ⟨nextAligned, descriptor, nextFault, nextAarch64, nextS2Fault, nextMro⟩
  simp only []
  refine walkScopedBindE ?_ (fun _ => walkScopedPureE _)
  apply walkScopedIteE
  · exact fun _ => walkScopedReturnedFault _ _
  · intro _
    refine walkScopedBindE ?_ fun newDescriptor => ?_
    · refine walkScopedBindE (walkScopedOccurrence 1605) fun label => ?_
      exact walkScopedMapE _ (walkScopedLiftSnapshot (congrUnknownVector label _)
        (S1WF.ArmFull.undefined_bitvector_at label _))
    refine walkScopedBindE ?_ (fun _ => walkScopedPureE _)
    exact walkScopedS1Retry WalkOff params va .Regime_EL20 acc n addr walkAddress walk nextMro
      1048576 _ (congrS1RetryStep params va acc n addr walkAddress walk nextMro)

end IsaWitness.ModelIface.Step.TwoRun.WalkCongr
