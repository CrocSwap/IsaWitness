/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.EdscrHdeDevices
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.LoopBodies
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.S1Translate
import IsaWitness.ModelIface.Step.Exception.Internal.Frames.S1WalkFrames
import IsaWitness.ModelIface.Step.Exception.Internal.Frames.CacheWalkFaultLoop
import IsaWitness.ModelIface.Step.Translate.Internal.Frames.CacheWalkFrame
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Core.FuelLoops
public import IsaWitness.ModelIface.Step.Kit.EvKnownI

/-!
# `WalkCongr.EdscrHdeS1`: `EdscrHdeIndepOn WalkOff` for `AArch64_S1Walk` & `AArch64_S1Translate`

Add-only port of `WalkCongr/{S1Loops,S1Walk,S1Translate}` to `EhScopedE WalkOff`.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

namespace IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure
open IsaWitness.Std.UserView.Decode.CacheWalk
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.Leak.WalkLoopBodies
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

theorem ehScopedLiftSnapshot {ε α : Type} {m : SailM α}
    (hm : EdscrHdeIndep m) (hf : Preserves walkSnapshot m) :
    EhScopedE WalkOff (liftM m : SailME ε α) :=
  ehScopedLiftE (ehToOn hm) (keepsOfFrame hf)

theorem ehScopedMapE {scope : State → Prop} {ε α β : Type} (f : α → β) {m : SailME ε α}
    (hm : EhScopedE scope m) : EhScopedE scope (f <$> m) := by
  have eq : ExceptT.run (f <$> m : SailME ε β) =
      (ExceptT.run m >>= fun r : Except (Sail.Error exception ⊕ ε) α => pure (r.map f)) := by
    simp only [Functor.map, ExceptT.map, ExceptT.run, ExceptT.mk]
    congr 1; funext r; cases r <;> rfl
  change EhScoped scope (ExceptT.run (f <$> m : SailME ε β))
  rw [eq]
  exact ehScopedBind hm (fun a => ehScopedPure (a.map f))

theorem ehScopedECongr {scope : State → Prop} {ε α : Type} {m n : SailME ε α}
    (htransfer : ∀ s1 s2, EdscrHdeEq s1 s2 → scope s1 → scope s2)
    (heq : ∀ s, scope s → ExceptT.run m s = ExceptT.run n s)
    (hn : EhScopedE scope n) : EhScopedE scope m :=
  ⟨edscrHdeIndepOn_congr htransfer heq hn.indep,
   fun hsc hr => hn.keeps hsc (by rw [← heq _ hsc]; exact hr)⟩

theorem ehScopedWalkAccessDescriptor {ε : Type} (top : Bool) (range : VARange)
    (access : AccessDescriptor) :
    EhScopedE WalkOff (liftM (CreateAccDescS1TTW top range access) : SailME ε AccessDescriptor) :=
  ehScopedLiftSnapshot (ehWalkAccessDescriptor top range access)
    (S1WF.ArmFull.Functions.CreateAccDescS1TTW top range access)

theorem ehScopedUpdateAccessDescriptor {ε : Type} (access : AccessDescriptor) :
    EhScopedE WalkOff (liftM (CreateAccDescTTEUpdate access) : SailME ε AccessDescriptor) :=
  ehScopedLiftSnapshot (ehUpdateAccessDescriptor access)
    (S1WF.ArmFull.Functions.CreateAccDescTTEUpdate access)

theorem ehScopedUntilE {ε σ : Type} {scope : IsaWitness.Std.State → Prop}
    (fuel : Nat) (cond : σ → SailME ε Bool) (body : σ → SailME ε σ)
    (hcond : ∀ st, EhScopedE scope (cond st))
    (hbody : ∀ st, EhScopedE scope (body st)) (init : σ) :
    EhScopedE scope (sailUntilFuelM fuel cond init body) := by
  induction fuel generalizing init with
  | zero =>
    unfold sailUntilFuelM
    refine ⟨⟨fun _ _ _ _ _ _ hr => ?_⟩, fun _ hr => ?_⟩
    · simp only [ExceptT.run, ExceptT.mk, monadLift, MonadLift.monadLift, ExceptT.lift,
        Functor.map, EStateM.map, loopFuelExhausted, throw] at hr
      cases hr
    · simp only [ExceptT.run, ExceptT.mk, monadLift, MonadLift.monadLift, ExceptT.lift,
        Functor.map, EStateM.map, loopFuelExhausted, throw] at hr
      cases hr
  | succ k ih =>
    unfold sailUntilFuelM
    refine ehScopedBindE (hbody init) fun next => ?_
    refine ehScopedBindE (hcond next) fun stop => ?_
    apply ehScopedIteE
    · exact fun _ => ehScopedPureE next
    · exact fun _ => ih next

theorem ehScopedS1RetryCondition (scope : State → Prop) (n : Nat) (state : S1Retry n) :
    EhScopedE scope (s1_loop0_condition n state) := by
  rcases state with ⟨aligned, address, old, descType, fault, new, aarch64, s2Fault, skl, walk⟩
  exact ehScopedPureE (new == old)

theorem ehScopedS1TableCondition (scope : State → Prop) (n : Nat) (state : S1Table n) :
    EhScopedE scope (s1_loop1_condition n state) := by
  rcases state with ⟨aligned, address, desc, descType, fault, aarch64, s2mro, skl, addrDesc, walk⟩
  exact ehScopedPureE (descType == DescriptorType.DescriptorType_Leaf)

theorem ehScopedS1Retry (scope : State → Prop) (params : S1TTWParams) (va : BitVec 64)
    (regime : Regime) (acc : AccessDescriptor) (n : Nat) (addr : FullAddress)
    (ad : AddressDescriptor) (walk : TTWState) (aligned : Bool) (fuel : Nat) (init : S1Retry n)
    (body : ∀ state, EhScopedE scope
      (s1_loop0_body params va regime acc n addr ad walk aligned state)) :
    EhScopedE scope (sailUntilFuelM fuel (s1_loop0_condition n) init
      (s1_loop0_body params va regime acc n addr ad walk aligned)) :=
  ehScopedUntilE fuel _ _ (ehScopedS1RetryCondition scope n) body init

theorem ehScopedS1Table (scope : State → Prop) (params : S1TTWParams) (va : BitVec 64)
    (regime : Regime) (acc : AccessDescriptor) (n : Nat) (walk : TTWState) (fuel : Nat)
    (init : S1Table n)
    (body : ∀ state, EhScopedE scope (s1_loop1_body params va regime acc n walk state)) :
    EhScopedE scope
      (sailUntilFuelM fuel (s1_loop1_condition n) init
        (s1_loop1_body params va regime acc n walk)) :=
  ehScopedUntilE fuel _ _ (ehScopedS1TableCondition scope n) body init

theorem ehScopedAssertE {ε : Type} (test : Bool) (msg : String) :
    EhScopedE WalkOff (liftM (ArmFull.assert test msg : SailM Unit) : SailME ε Unit) :=
  ehScopedLiftE (ehToOn (ehAssert test msg)) (keepsAssert test msg)

theorem ehScopedOccurrence {ε : Type} (site : Nat) :
    EhScopedE WalkOff (liftM (ArmFull.occLabel site) : SailME ε ChoiceLabel) :=
  ehScopedLiftSnapshot (ehOccLabel site) (S1WF.ArmFull.occLabel site)

theorem ehScopedReturnedFault {n : Nat} {α : Type} (fault : FaultRecord) (fallback : α) :
    EhScopedE WalkOff (do
      let address ← liftM (__UNKNOWN_AddressDescriptor ())
      let walk ← liftM (__UNKNOWN_TTWState ())
      let bits ← Sail.BitVec.castWidth <$> liftM (__UNKNOWN_bits n)
      SailME.throw (fault, address, walk, bits)
      pure fallback : SailME (FaultRecord × AddressDescriptor × TTWState × BitVec n) α) := by
  refine ehScopedBindE
    (ehScopedLiftSnapshot (by ev_known_i EdscrHdeLeaf) (by ev_known_i S1WF)) fun _ => ?_
  refine ehScopedBindE
    (ehScopedLiftSnapshot (by ev_known_i EdscrHdeLeaf) (by ev_known_i S1WF)) fun _ => ?_
  refine ehScopedBindE (ehScopedMapE _ (ehScopedLiftSnapshot
    (by ev_known_i EdscrHdeLeaf) (by ev_known_i S1WF))) fun _ => ?_
  exact ehScopedBindE (ehScopedEarly _) (fun _ => ehScopedPureE _)

theorem ehS1RetryStep (params : S1TTWParams) (va : BitVec 64) (acc : AccessDescriptor)
    (n : Nat) (table : FullAddress) (address : AddressDescriptor) (root : TTWState)
    (aligned : Bool) (values : S1Retry n) :
    EhScopedE WalkOff
      (s1_loop0_body params va .Regime_EL20 acc n table address root aligned values) := by
  rcases values with ⟨a, oldAddress, desc, oldType, fault, newDesc, aarch64, s2fault, skl, state⟩
  unfold s1_loop0_body
  simp only []
  refine ehScopedBindE
    (ehScopedLiftSnapshot
      (EdscrHdeLeaf.ArmFull.Functions.AArch64_DecodeDescriptorType _ _ _ _ _)
      (S1WF.ArmFull.Functions.AArch64_DecodeDescriptorType n _ _ _ _ _)) fun kind => ?_
  refine ehScopedBindE ?_ (fun data => ?_)
  · cases kind
    case DescriptorType_Table =>
      simp only []
      refine ehScopedBindE (ehScopedLiftSnapshot
        (EdscrHdeLeaf.ArmFull.Functions.AArch64_S1NextWalkStateTable _ _ _ _ _)
        (S1WF.ArmFull.Functions.AArch64_S1NextWalkStateTable n _ _ _ _ _)) fun nextTable => ?_
      refine ehScopedBindE ?_ fun nextSkip => ?_
      · apply ehScopedIteE
        · intro _
          exact ehScopedBindE (ehScopedAssertE _ _) (fun _ => ehScopedPureE _)
        · exact fun _ => ehScopedPureE _
      refine ehScopedBindE
        (ehScopedLiftSnapshot (by ev_known_i EdscrHdeLeaf) (by ev_known_i S1WF))
        fun nextEntry => ?_
      refine ehScopedBindE
        (ehScopedLiftSnapshot (by ev_known_i EdscrHdeLeaf) (by ev_known_i S1WF))
        fun outOfRange => ?_
      refine ehScopedBindE ?_ (fun _ => ehScopedPureE _)
      apply ehScopedIteE
      · exact fun _ => ehScopedReturnedFault _ _
      · intro _
        refine ehScopedBindE ?_ fun updated => ?_
        · apply ehScopedIteE
          · intro _
            exact ehScopedBindE (ehScopedAssertE _ _) (fun _ => ehScopedPureE _)
          · exact fun _ => ehScopedPureE _
        refine ehScopedBindE ?_ fun blocked => ?_
        · apply ehScopedIteE
          · exact fun _ =>
              ehScopedLiftSnapshot (by ev_known_i EdscrHdeLeaf) (by ev_known_i S1WF)
          · exact fun _ => ehScopedPureE _
        refine ehScopedBindE ?_ (fun _ => ehScopedPureE _)
        apply ehScopedIteE
        · exact fun _ => ehScopedReturnedFault _ _
        · exact fun _ => ehScopedPureE _
    case DescriptorType_Leaf =>
      simp only []
      exact ehScopedBindE (ehScopedLiftSnapshot
        (EdscrHdeLeaf.ArmFull.Functions.AArch64_S1NextWalkStateLeaf _ _ _ _ _ _)
        (S1WF.ArmFull.Functions.AArch64_S1NextWalkStateLeaf n _ _ _ _ _ _))
        (fun _ => ehScopedPureE _)
    case DescriptorType_Invalid =>
      simp only []
      exact ehScopedReturnedFault _ _
  · rcases data with ⟨nextAddress, nextFault, nextDesc, nextSkl, nextState⟩
    simp only [show (Regime.Regime_EL20 == Regime.Regime_EL10) = false from rfl,
      Bool.false_eq_true, ite_false, pure_bind]
    refine ehScopedBindE ?_ (fun _ => ehScopedPureE _)
    apply ehScopedIteE
    · intro _
      refine ehScopedBindE ?_ fun _ => ?_
      · refine ehScopedBindE
          (ehScopedLiftSnapshot (ehOccLabel _) (S1WF.ArmFull.occLabel _)) fun label => ?_
        exact ehScopedLiftSnapshot (by ev_known_i EdscrHdeLeaf) (by ev_known_i S1WF)
      refine ehScopedBindE (ehScopedUpdateAccessDescriptor _) fun access => ?_
      refine ehScopedBindE (ehScopedAssertE _ _) fun _ => ?_
      refine ehScopedBindE (ehScopedSwapE _ _ _ _ _ _ _) fun result => ?_
      apply ehScopedIteE
      · intro _
        exact ehScopedBindE (ehScopedReturnedFault _ ()) (fun _ => ehScopedPureE _)
      · exact fun _ => ehScopedPureE _
    · exact fun _ => ehScopedPureE _

theorem ehS1TableStep (params : S1TTWParams) (va : BitVec 64) (acc : AccessDescriptor)
    (n : Nat) (root : TTWState) (values : S1Table n) :
    EhScopedE WalkOff (s1_loop1_body params va .Regime_EL20 acc n root values) := by
  rcases values with ⟨aligned, addr, desc, kind, fault, aarch64, s2mro, skl, walkAddress, walk⟩
  unfold s1_loop1_body
  simp only [show (Regime.Regime_EL20 == Regime.Regime_EL10) = false from rfl,
    Bool.false_eq_true, ite_false, pure_bind]
  refine ehScopedBindE (ehScopedWalkAccessDescriptor _ _ _) fun access => ?_
  refine ehScopedBindE ?_ fun s2fault => ?_
  · refine ehScopedBindE (ehScopedOccurrence 1603) fun label => ?_
    exact ehScopedLiftSnapshot (by ev_known_i EdscrHdeLeaf) (by ev_known_i S1WF)
  refine ehScopedBindE ?_ fun _ => ?_
  · refine ehScopedBindE (ehScopedOccurrence 1604) fun label => ?_
    exact ehScopedLiftSnapshot (by ev_known_i EdscrHdeLeaf) (by ev_known_i S1WF)
  refine ehScopedBindE ?_ fun fetched => ?_
  · refine ehScopedBindE (ehScopedAssertE _ _) fun _ => ?_
    exact ehScopedBindE (ehScopedMapE _ (ehScopedFetchE _ _ _ _ _ _))
      fun _ => ehScopedPureE _
  rcases fetched with ⟨nextAligned, descriptor, nextFault, nextAarch64, nextS2Fault, nextMro⟩
  simp only []
  refine ehScopedBindE ?_ (fun _ => ehScopedPureE _)
  apply ehScopedIteE
  · exact fun _ => ehScopedReturnedFault _ _
  · intro _
    refine ehScopedBindE ?_ fun newDescriptor => ?_
    · refine ehScopedBindE (ehScopedOccurrence 1605) fun label => ?_
      exact ehScopedMapE _ (ehScopedLiftSnapshot (ehUnknownVector label _)
        (S1WF.ArmFull.undefined_bitvector_at label _))
    refine ehScopedBindE ?_ (fun _ => ehScopedPureE _)
    exact ehScopedS1Retry WalkOff params va .Regime_EL20 acc n addr walkAddress walk nextMro
      1048576 _ (ehS1RetryStep params va acc n addr walkAddress walk nextMro)


theorem ehScopedFalseTlbE {ε α : Type} (next : Bool → SailME ε α)
    (h : EhScopedE WalkOff (next false)) :
    EhScopedE WalkOff
      ((liftM (ArmFull.readReg Register.__tlb_enabled : SailM Bool) : SailME ε Bool) >>= next) := by
  refine ehScopedECongr (n := next false) (fun _ _ => walkOff_edscrHdeEq) (fun s off => ?_) h
  simp only [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk, EStateM.bind,
    liftM, monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map, EStateM.map, tlbOffRun off]

theorem ehScopedUnknownBoolSite {ε : Type} (site : Nat) :
    EhScopedE WalkOff (do
      let label ← liftM (ArmFull.occLabel site)
      liftM (ArmFull.undefined_bool_at label ()) : SailME ε Bool) := by
  refine ehScopedBindE (ehScopedOccurrence _) fun label => ?_
  exact ehScopedLiftSnapshot (ehUnknownBool label) (S1WF.ArmFull.undefined_bool_at label ())

theorem ehScopedFaultValue (n : Nat) (fault : FaultRecord) :
    EhScopedE WalkOff (do
      let address ← liftM (__UNKNOWN_AddressDescriptor ())
      let walk ← liftM (__UNKNOWN_TTWState ())
      let bits ← Sail.BitVec.castWidth <$> liftM (__UNKNOWN_bits n)
      pure (fault, address, walk, bits) :
        SailME (FaultRecord × AddressDescriptor × TTWState × BitVec n)
          (FaultRecord × AddressDescriptor × TTWState × BitVec n)) := by
  refine ehScopedBindE
    (ehScopedLiftSnapshot (by ev_known_i EdscrHdeLeaf) (by ev_known_i S1WF)) fun _ => ?_
  refine ehScopedBindE
    (ehScopedLiftSnapshot (by ev_known_i EdscrHdeLeaf) (by ev_known_i S1WF)) fun _ => ?_
  refine ehScopedBindE (ehScopedMapE _ (ehScopedLiftSnapshot
    (by ev_known_i EdscrHdeLeaf) (by ev_known_i S1WF))) fun _ => ?_
  exact ehScopedPureE _

theorem EdscrHdeLeaf.impdefCacheMaintenanceAccessFlag :
    EdscrHdeIndep (__IMPDEF_boolean "Generate access flag fault on IC/DC operations") := by
  simp only [ArmFull.Functions.__IMPDEF_boolean, ArmFull.Functions.ImpDefBool, String.reduceBEq,
    Bool.false_eq_true, ite_false]
  eh_step

theorem ehS1Walk (f : FaultRecord) (params : S1TTWParams) (va : BitVec 64)
    (acc : AccessDescriptor) (n : Nat) :
    EdscrHdeIndepOn WalkOff (AArch64_S1Walk f params va .Regime_EL20 acc n) := by
  rw [show AArch64_S1Walk f params va .Regime_EL20 acc n = _ from
    funext (s1_source f params va .Regime_EL20 acc n)]
  apply ehScopedRunE
  refine ehScopedBindE (ehScopedUnknownBoolSite 1591) fun aarch64 => ?_
  refine ehScopedBindE (ehScopedUnknownBoolSite 1592) fun aligned => ?_
  refine ehScopedBindE ?_ fun tlbContext => ?_
  · refine ehScopedBindE (ehScopedOccurrence 1593) fun label => ?_
    exact ehScopedLiftSnapshot (by ev_known_i EdscrHdeLeaf) (by ev_known_i S1WF)
  refine ehScopedBindE ?_ fun tlbRecord => ?_
  · refine ehScopedBindE (ehScopedOccurrence 1594) fun label => ?_
    exact ehScopedLiftSnapshot (by ev_known_i EdscrHdeLeaf) (by ev_known_i S1WF)
  apply ehScopedFalseTlbE
  simp only [Bool.false_eq_true, ite_false, pure_bind,
    show (Regime.Regime_EL20 == Regime.Regime_EL10) = false from rfl]
  refine ehScopedBindE ?_ fun epd => ?_
  · apply ehScopedIteE
    · intro _
      exact ehScopedBindE
        (ehScopedLiftSnapshot (by ev_known_i EdscrHdeLeaf) (by ev_known_i S1WF))
        (fun _ => ehScopedPureE _)
    · exact fun _ => ehScopedPureE _
  apply ehScopedIteE
  · exact fun _ => ehScopedFaultValue _ _
  · intro _
    refine ehScopedBindE
      (ehScopedLiftSnapshot (by ev_known_i EdscrHdeLeaf) (by ev_known_i S1WF))
      fun initial => ?_
    refine ehScopedBindE ?_ fun descriptor => ?_
    · refine ehScopedBindE (ehScopedOccurrence 1595) fun label => ?_
      exact ehScopedMapE _ (ehScopedLiftSnapshot (ehUnknownVector label _)
        (S1WF.ArmFull.undefined_bitvector_at label _))
    refine ehScopedBindE ?_ fun initialAddress => ?_
    · refine ehScopedBindE (ehScopedOccurrence 1596) fun label => ?_
      exact ehScopedLiftSnapshot (by ev_known_i EdscrHdeLeaf) (by ev_known_i S1WF)
    refine ehScopedBindE
      (ehScopedLiftSnapshot (by ev_known_i EdscrHdeLeaf) (by ev_known_i S1WF))
      fun mecid => ?_
    refine ehScopedBindE
      (ehScopedLiftSnapshot (by ev_known_i EdscrHdeLeaf) (by ev_known_i S1WF))
      fun enabled => ?_
    refine ehScopedBindE ?_ fun address => ?_
    · apply ehScopedIteE
      · intro _
        exact ehScopedBindE
          (ehScopedLiftSnapshot (by ev_known_i EdscrHdeLeaf) (by ev_known_i S1WF))
          (fun _ => ehScopedPureE _)
      · exact fun _ => ehScopedPureE _
    refine ehScopedBindE ?_ fun kind => ?_
    · refine ehScopedBindE (ehScopedOccurrence 1597) fun label => ?_
      exact ehScopedLiftSnapshot (by ev_known_i EdscrHdeLeaf) (by ev_known_i S1WF)
    refine ehScopedBindE
      (ehScopedLiftSnapshot (by ev_known_i EdscrHdeLeaf) (by ev_known_i S1WF))
      fun entry => ?_
    refine ehScopedBindE
      (ehScopedLiftSnapshot (by ev_known_i EdscrHdeLeaf) (by ev_known_i S1WF))
      fun badAddress => ?_
    apply ehScopedIteE
    · exact fun _ => ehScopedFaultValue _ _
    · intro _
      refine ehScopedBindE
        (ehScopedS1Table WalkOff params va .Regime_EL20 acc n initial 1048576 _
          (ehS1TableStep params va acc n initial)) fun final => ?_
      rcases final with ⟨_, _, descriptor, descType, fault, _, _, _, walkAddress, walk⟩
      simp only []
      refine ehScopedBindE
        (ehScopedLiftSnapshot (by ev_known_i EdscrHdeLeaf) (by ev_known_i S1WF))
        fun oa => ?_
      refine ehScopedBindE ?_ fun contiguousFault => ?_
      · apply ehScopedIteE
        · exact fun _ =>
            ehScopedLiftSnapshot (by ev_known_i EdscrHdeLeaf) (by ev_known_i S1WF)
        · exact fun _ => ehScopedPureE _
      refine ehScopedBindE ?_ fun finalFault => ?_
      · apply ehScopedIteE
        · exact fun _ => ehScopedPureE _
        · intro _
          refine ehScopedBindE ?_ fun blocks => ?_
          · apply ehScopedIteE
            · exact fun _ =>
                ehScopedLiftSnapshot (by ev_known_i EdscrHdeLeaf) (by ev_known_i S1WF)
            · exact fun _ => ehScopedPureE _
          apply ehScopedIteE
          · exact fun _ => ehScopedPureE _
          · intro _
            refine ehScopedBindE (ehScopedAssertE _ _) fun _ => ?_
            refine ehScopedBindE
              (ehScopedLiftSnapshot (by ev_known_i EdscrHdeLeaf) (by ev_known_i S1WF))
              fun amec => ?_
            apply ehScopedIteE
            · exact fun _ => ehScopedPureE _
            · intro _
              refine ehScopedBindE
                (ehScopedLiftSnapshot (by ev_known_i EdscrHdeLeaf) (by ev_known_i S1WF))
                fun badOutput => ?_
              apply ehScopedIteE
              · exact fun _ => ehScopedPureE _
              · intro _
                refine ehScopedBindE ?_ (fun _ => ehScopedPureE _)
                apply ehScopedIteE
                · intro _
                  refine ehScopedBindE ?_ (fun _ => ehScopedPureE _)
                  apply ehScopedIteE
                  · intro _
                    exact ehScopedBindE (ehScopedLiftSnapshot
                      EdscrHdeLeaf.impdefCacheMaintenanceAccessFlag (by ev_known_i S1WF))
                      (fun _ => ehScopedPureE _)
                  · exact fun _ => ehScopedPureE _
                · exact fun _ => ehScopedPureE _
      apply ehScopedIteE
      · exact fun _ => ehScopedFaultValue _ _
      · intro _
        rw [bind_assoc]
        apply ehScopedFalseTlbE
        simp only [Bool.false_and, Bool.false_eq_true, ite_false, pure_bind]
        exact ehScopedPureE _


section S1Trans

theorem EdscrHdeLeaf.impdefEffectiveShareability :
    EdscrHdeIndep (__IMPDEF_boolean "Apply effective shareability at stage 1") := by
  simp only [ArmFull.Functions.__IMPDEF_boolean, ArmFull.Functions.ImpDefBool, String.reduceBEq,
    Bool.false_eq_true, ite_false, ite_true]
  eh_step


macro "eh_scoped_leaf" : tactic => `(tactic| first
  | (ev_head AArch64_S1Walk; first
      | exact ehS1Walk _ _ _ _ _
      | exact keepsOfFrame (S1WF.ArmFull.Functions.AArch64_S1Walk _ _ _ _ _ _))
  | (ev_head ArmFull.readReg; first
      | exact ehToOn (ehRegRead _ (fun _ _ => rfl))
      | exact keepsOfFrame (S1WF.ArmFull.readReg _))
  | (ev_head AArch64_S1HasAlignmentFault; first
      | exact ehToOn
          (EdscrHdeLeaf.ArmFull.Functions.AArch64_S1HasAlignmentFault _ _ _ _)
      | exact keepsOfFrame (S1WF.ArmFull.Functions.AArch64_S1HasAlignmentFault _ _ _ _))
  | (ev_head AArch64_MemSwapTableDesc; first
      | exact ehSwapTableDescriptor _ _ _ _ _ _ _
      | exact keepsWalkSwap _ _ _ _ _ _ _)
  | (ev_head CreateAccDescTTEUpdate; first
      | exact ehToOn (ehUpdateAccessDescriptor _)
      | exact keepsOfFrame (S1WF.ArmFull.Functions.CreateAccDescTTEUpdate _))
  | (ev_head ArmFull.occLabel; first
      | exact ehToOn (ehOccLabel _)
      | exact keepsOfFrame (S1WF.ArmFull.occLabel _))
  | (ev_head ArmFull.assert; first
      | exact ehToOn (ehAssert _ _)
      | exact keepsAssert _ _)
  | (ev_head ArmFull.readReg; first
      | exact ehToOn (congrBankBool _ rfl)
      | exact ehToOn (congrBank64 _ rfl)
      | exact ehToOn (congrBank128 _ rfl)
      | exact ehToOn (congrBank32 _ rfl)
      | exact ehToOn (congrBank2 _ rfl)
      | exact ehToOn (congrBankInt _ rfl)
      | exact ehToOn (congrBankSignal _ rfl)
      | exact keepsReadReg _)
  | (ev_head __IMPDEF_boolean; first
      | exact ehToOn EdscrHdeLeaf.impdefEffectiveShareability
      | exact keepsOfFrame (S1WF.ArmFull.Functions.__IMPDEF_boolean _))
  | (ev_head ArmFull.undefined_bool_at; first
      | exact ehToOn (ehUnknownBool _)
      | exact keepsOfFrame (S1WF.ArmFull.undefined_bool_at _ _))
  | (ev_head ArmFull.undefined_bitvector_at; first
      | exact ehToOn (ehUnknownVector _ _)
      | exact keepsOfFrame (S1WF.ArmFull.undefined_bitvector_at _ _))
  | exact ehToOn (by ev_known_i EdscrHdeLeaf)
  | exact ehToOn (by ev_known_i EdscrHdeLeaf)
  | exact keepsOfFrame (by ev_known_i S1WF))

macro "walk_scoped_step" : tactic => `(tactic| repeat'
  first
  | (intro x)
  | ev_beta
  | ev_jp
  | ev_hyp
  | (ev_head Pure.pure; exact ehScopedPureE _)
  | (ev_head ArmFull.SailME.throw; exact ehScopedEarly _)
  | (ev_head liftM; refine ehScopedLiftE ?_ ?_ <;> eh_scoped_leaf)
  | (ev_head Bind.bind; first
      | rw [pure_bind]
      | rw [ite_eq_right Bool.false_ne_true]
      | refine ehScopedBindE ?_ (fun _ => ?_))
  | (ev_head sailUntilFuelM; refine ehScopedUntilE _ _ _ ?_ ?_ _ <;> intro _ <;> first
      | exact ehScopedS1TranslateCondition _
      | exact ehScopedS1TranslateBody _ _ _ _ _ _ _)
  | (ev_head ite; first
      | refine ehScopedIteE _ (fun h => absurd h (by decide)) (fun _ => ?_)
      | refine ehScopedIteE _ (fun _ => ?_) (fun h => absurd h (by decide))
      | refine ehScopedIteE _ (fun _ => ?_) (fun _ => ?_))
  | (ev_head Functor.map; refine ehScopedMapE _ ?_)
  | (ev_head dite; split)
  | ev_casesOn
  | ev_cases)

theorem ehScopedS1TranslateBody (va : BitVec 64) (aligned : Bool) (acc : AccessDescriptor)
    (params : S1TTWParams) (mn mx : Int) (state : _) :
    EhScopedE WalkOff
      (IsaWitness.Std.Translate.Loop.StageLoopBodies.s1_loop0_body
        .Regime_EL20 va aligned acc params mn mx state) := by
  unfold IsaWitness.Std.Translate.Loop.StageLoopBodies.s1_loop0_body
  rw [show (Regime.Regime_EL20 == Regime.Regime_EL10) = false from rfl]
  walk_scoped_step

theorem ehScopedS1TranslateCondition (state : _) :
    EhScopedE WalkOff (IsaWitness.Std.Translate.Loop.StageLoopBodies.s1_loop0_condition state) := by
  unfold IsaWitness.Std.Translate.Loop.StageLoopBodies.s1_loop0_condition
  walk_scoped_step

theorem ehS1Translate (f : FaultRecord) (va : BitVec 64) (aligned : Bool)
    (acc : AccessDescriptor) :
    EdscrHdeIndepOn WalkOff (AArch64_S1Translate f .Regime_EL20 va aligned acc) := by
  rw [show AArch64_S1Translate f .Regime_EL20 va aligned acc = _ from
    funext (IsaWitness.Std.Translate.Loop.StageLoopBodies.s1_source f .Regime_EL20 va aligned acc)]
  apply ehScopedRunE
  walk_scoped_step
  all_goals first
    | exact ehScopedUntilE _ _ _ (fun a => ehScopedS1TranslateCondition a)
        (fun a => ehScopedS1TranslateBody _ _ _ _ _ _ a) _
    | skip


end S1Trans
end IsaWitness.ModelIface.Step.TwoRun.WalkCongr
