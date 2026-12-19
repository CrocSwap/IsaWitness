/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Step.Exception.Internal.Frames.CacheWalkFaultLoop
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.LoopBodies
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Pair
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Core.FuelLoops
public import IsaWitness.ModelIface.Core.Tools.Pilot.ExceptLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.InvariantLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopFrame
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.LeafAttributes
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Descriptor
import IsaWitness.ModelIface.Step.Exception.Internal.Frames.S1WalkFrames
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Oracle
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Kit.EvKnownI

/-! Paired stage-one descriptor table and retry loops. -/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Leak.WalkLoopBodies
set_option autoImplicit false
set_option maxHeartbeats 350000

theorem scopedS1RetryCondition (scope : State → Prop) (n : Nat) (state : S1Retry n) :
    ScopedE scope (s1_loop0_condition n state) := by
  rcases state with ⟨aligned, address, old, descType, fault, new, aarch64, s2Fault, skl, walk⟩
  exact scopedPure (Except.ok (new == old))

theorem scopedS1TableCondition (scope : State → Prop) (n : Nat) (state : S1Table n) :
    ScopedE scope (s1_loop1_condition n state) := by
  rcases state with ⟨aligned, address, desc, descType, fault, aarch64, s2mro, skl, addrDesc, walk⟩
  exact scopedPure (Except.ok (descType == DescriptorType.DescriptorType_Leaf))

theorem scopedS1Retry (scope : State → Prop) (params : S1TTWParams) (va : BitVec 64)
    (regime : Regime) (acc : AccessDescriptor) (n : Nat) (addr : FullAddress)
        (ad : AddressDescriptor)
    (walk : TTWState) (aligned : Bool) (fuel : Nat) (init : S1Retry n)
    (body : ∀ state, ScopedE scope
     (s1_loop0_body params va regime acc n addr ad walk aligned state)) :
    ScopedE scope (sailUntilFuelM fuel (s1_loop0_condition n) init
      (s1_loop0_body params va regime acc n addr ad walk aligned)) :=
  scopedUntilE fuel _ _ (scopedS1RetryCondition scope n) body init

theorem scopedS1Table (scope : State → Prop) (params : S1TTWParams) (va : BitVec 64)
    (regime : Regime) (acc : AccessDescriptor) (n : Nat) (walk : TTWState) (fuel : Nat)
        (init : S1Table n)
    (body : ∀ state, ScopedE scope (s1_loop1_body params va regime acc n walk state)) :
    ScopedE scope
        (sailUntilFuelM fuel (s1_loop1_condition n) init
         (s1_loop1_body params va regime acc n walk)) :=
  scopedUntilE fuel _ _ (scopedS1TableCondition scope n) body init
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure
open IsaWitness.Std.UserView.Decode.CacheWalk
open IsaWitness.Std.Leak.WalkLoopBodies
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 800000

theorem scopedPureE {ε α : Type} (x : α) :
    ScopedE WalkOff (pure x : SailME ε α) := scopedPure (Except.ok x)

theorem scopedEarlyE {ε α : Type} (x : ε) :
    ScopedE WalkOff (SailME.throw x : SailME ε α) :=
  scopedPure (Except.error (Sum.inr x : Sail.Error exception ⊕ ε))

theorem scopedIteE {ε α : Type} (p : Prop) [Decidable p] {a b : SailME ε α}
    (yes : p → ScopedE WalkOff a) (no : ¬ p → ScopedE WalkOff b) :
    ScopedE WalkOff (if p then a else b) := by
  split
  · exact yes ‹_›
  · exact no ‹_›

theorem scopedAssertE {ε : Type} (test : Bool) (msg : String) :
    ScopedE WalkOff (liftM (ArmFull.assert test msg : SailM Unit) : SailME ε Unit) :=
  scopedLiftE (checkedToScoped (checkedAssert test msg)) (keepsAssert test msg)

theorem scopedReturnedFault {n : Nat} {α : Type} (fault : FaultRecord) (fallback : α) :
    ScopedE WalkOff (do
      let address ← liftM (__UNKNOWN_AddressDescriptor ())
      let walk ← liftM (__UNKNOWN_TTWState ())
      let bits ← Sail.BitVec.castWidth <$> liftM (__UNKNOWN_bits n)
      SailME.throw (fault, address, walk, bits)
      pure fallback : SailME (FaultRecord × AddressDescriptor × TTWState × BitVec n) α) := by
  refine scopedBindE (scopedLiftSnapshot (by ev_known_i C6WalkQueryLeaf) (by ev_known_i S1WF)) fun _
      => ?_
  refine scopedBindE (scopedLiftSnapshot (by ev_known_i C6WalkQueryLeaf) (by ev_known_i S1WF)) fun _
      => ?_
  refine scopedBindE (scopedMapE _ (scopedLiftSnapshot
    (by ev_known_i C6WalkQueryLeaf) (by ev_known_i S1WF))) fun _ => ?_
  exact scopedBindE (scopedEarlyE _) (fun _ => scopedPureE _)

theorem checkedS1RetryStep (params : S1TTWParams) (va : BitVec 64) (acc : AccessDescriptor)
    (n : Nat) (table : FullAddress) (address : AddressDescriptor) (root : TTWState) (aligned : Bool)
    (values : S1Retry n) :
    ScopedE WalkOff (s1_loop0_body params va .Regime_EL20 acc n table address root aligned values)
        :=
      by
  rcases values with ⟨a, oldAddress, desc, oldType, fault, newDesc, aarch64, s2fault, skl, state⟩
  unfold s1_loop0_body
  simp only []
  refine scopedBindE
    (scopedLiftSnapshot
      (C6WalkQueryLeaf.ArmFull.Functions.AArch64_DecodeDescriptorType _ _ _ _ _)
      (S1WF.ArmFull.Functions.AArch64_DecodeDescriptorType n _ _ _ _ _)) fun kind => ?_
  refine scopedBindE ?_ (fun data => ?_)
  · cases kind
    case DescriptorType_Table =>
      simp only []
      refine scopedBindE (scopedLiftSnapshot
        (C6WalkQueryLeaf.ArmFull.Functions.AArch64_S1NextWalkStateTable _ _ _ _ _)
        (S1WF.ArmFull.Functions.AArch64_S1NextWalkStateTable n _ _ _ _ _)) fun nextTable => ?_
      refine scopedBindE ?_ fun nextSkip => ?_
      · apply scopedIteE
        · intro _
          exact scopedBindE (scopedAssertE _ _) (fun _ => scopedPureE _)
        · exact fun _ => scopedPureE _
      refine scopedBindE (scopedLiftSnapshot (by ev_known_i C6WalkQueryLeaf) (by ev_known_i S1WF))
          fun nextEntry => ?_
      refine scopedBindE (scopedLiftSnapshot (by ev_known_i C6WalkQueryLeaf) (by ev_known_i S1WF))
          fun outOfRange => ?_
      refine scopedBindE ?_ (fun _ => scopedPureE _)
      apply scopedIteE
      · exact fun _ => scopedReturnedFault _ _
      · intro _
        refine scopedBindE ?_ fun updated => ?_
        · apply scopedIteE
          · intro _
            exact scopedBindE (scopedAssertE _ _) (fun _ => scopedPureE _)
          · exact fun _ => scopedPureE _
        refine scopedBindE ?_ fun blocked => ?_
        · apply scopedIteE
          · exact fun _ => scopedLiftSnapshot (by ev_known_i C6WalkQueryLeaf) (by ev_known_i S1WF)
          · exact fun _ => scopedPureE _
        refine scopedBindE ?_ (fun _ => scopedPureE _)
        apply scopedIteE
        · exact fun _ => scopedReturnedFault _ _
        · exact fun _ => scopedPureE _
    case DescriptorType_Leaf =>
      simp only []
      exact scopedBindE (scopedLiftSnapshot
        (C6WalkQueryLeaf.ArmFull.Functions.AArch64_S1NextWalkStateLeaf _ _ _ _ _ _)
        (S1WF.ArmFull.Functions.AArch64_S1NextWalkStateLeaf n _ _ _ _ _ _))
        (fun _ => scopedPureE _)
    case DescriptorType_Invalid =>
      simp only []
      exact scopedReturnedFault _ _
  · rcases data with ⟨nextAddress, nextFault, nextDesc, nextSkl, nextState⟩
    simp only [show (Regime.Regime_EL20 == Regime.Regime_EL10) = false from rfl,
      Bool.false_eq_true, ite_false, pure_bind]
    refine scopedBindE ?_ (fun _ => scopedPureE _)
    apply scopedIteE
    · intro _
      refine scopedBindE ?_ fun _ => ?_
      · refine scopedBindE (scopedLiftSnapshot (pairedOccLabel _) (S1WF.ArmFull.occLabel _)) fun
          label => ?_
        exact scopedLiftSnapshot (by ev_known_i C6WalkOracleLeaf) (by ev_known_i S1WF)
      refine scopedBindE (scopedUpdateAccessDescriptor _) fun access => ?_
      refine scopedBindE (scopedAssertE _ _) fun _ => ?_
      refine scopedBindE (scopedSwapE _ _ _ _ _ _ _) fun result => ?_
      apply scopedIteE
      · intro _
        exact scopedBindE (scopedReturnedFault _ ()) (fun _ => scopedPureE _)
      · exact fun _ => scopedPureE _
    · exact fun _ => scopedPureE _
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure
open IsaWitness.Std.UserView.Decode.CacheWalk
open IsaWitness.Std.Leak.WalkLoopBodies
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

theorem scopedOccurrence {ε : Type} (site : Nat) :
    ScopedE WalkOff (liftM (ArmFull.occLabel site) : SailME ε ChoiceLabel) :=
  scopedLiftSnapshot (pairedOccLabel site) (S1WF.ArmFull.occLabel site)

theorem checkedS1TableStep (params : S1TTWParams) (va : BitVec 64) (acc : AccessDescriptor)
    (n : Nat) (root : TTWState) (values : S1Table n) :
    ScopedE WalkOff (s1_loop1_body params va .Regime_EL20 acc n root values) := by
  rcases values with ⟨aligned, addr, desc, kind, fault, aarch64, s2mro, skl, walkAddress, walk⟩
  unfold s1_loop1_body
  simp only [show (Regime.Regime_EL20 == Regime.Regime_EL10) = false from rfl,
    Bool.false_eq_true, ite_false, pure_bind]
  refine scopedBindE (scopedWalkAccessDescriptor _ _ _) fun access => ?_
  refine scopedBindE ?_ fun s2fault => ?_
  · refine scopedBindE (scopedOccurrence 1603) fun label => ?_
    exact scopedLiftSnapshot (by ev_known_i C6WalkOracleLeaf) (by ev_known_i S1WF)
  refine scopedBindE ?_ fun _ => ?_
  · refine scopedBindE (scopedOccurrence 1604) fun label => ?_
    exact scopedLiftSnapshot (by ev_known_i C6WalkOracleLeaf) (by ev_known_i S1WF)
  refine scopedBindE ?_ fun fetched => ?_
  · refine scopedBindE (scopedAssertE _ _) fun _ => ?_
    exact scopedBindE (scopedMapE _ (scopedFetchE _ _ _ _ _ _)) fun _ => scopedPureE _
  rcases fetched with ⟨nextAligned, descriptor, nextFault, nextAarch64, nextS2Fault, nextMro⟩
  simp only []
  refine scopedBindE ?_ (fun _ => scopedPureE _)
  apply scopedIteE
  · exact fun _ => scopedReturnedFault _ _
  · intro _
    refine scopedBindE ?_ fun newDescriptor => ?_
    · refine scopedBindE (scopedOccurrence 1605) fun label => ?_
      exact scopedMapE _ (scopedLiftSnapshot (checkedUnknownVector label _)
        (S1WF.ArmFull.undefined_bitvector_at label _))
    refine scopedBindE ?_ (fun _ => scopedPureE _)
    exact scopedS1Retry WalkOff params va .Regime_EL20 acc n addr walkAddress walk nextMro 1048576 _
      (checkedS1RetryStep params va acc n addr walkAddress walk nextMro)
end
