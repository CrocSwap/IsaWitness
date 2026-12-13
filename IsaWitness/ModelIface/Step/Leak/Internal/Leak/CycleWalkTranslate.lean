/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkNoExplicit
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkNoExplicit
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Descriptor
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.S1Loops
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.S1Walk
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.S1Translate
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Translate
public import IsaWitness.ModelIface.Step.Shims

/-!
# `IsaWitness.Std.UserView.Leak.Internal.Leak.CycleWalkTranslate`: `AArch64_TranslateAddress` emits
    only `NonGicNonExplicit` events

Assembles `translateAddress_nonGicNonExplicit` from `CycleWalkNoExplicit` across `AArch64_S1Walk`,
`AArch64_S1Translate`, `AArch64_FullTranslate`, and `AArch64_TranslateAddress` under the release
walk controls (`EL2&0`, `TLB off`, `RME off`, `MDE = HDE = 0`).
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Leak IsaWitness.Std.Kit.Closure
open IsaWitness.Std.UserView.Decode.CacheWalk
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.Translate.Loop.WalkLoopBodies IsaWitness.Std.Translate.Loop.WalkLoopLaws
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private theorem wneE_liftSnapshot {ε α : Type} {m : SailM α}
    (hev : Preserves eventsObs m) (hsnap : Preserves walkSnapshot m) :
    ScopedWalkNoExplicitE (ε := ε) WalkOff (liftM m) :=
  wneE_lift (ScopedWalkNoExplicit.of_preserves_events hev) (keepsOfFrame hsnap)

private theorem wneE_falseTlb {ε α : Type} (next : Bool → SailME ε α)
    (h : ScopedWalkNoExplicitE WalkOff (next false)) :
    ScopedWalkNoExplicitE WalkOff
      ((liftM (ArmFull.readReg Register.__tlb_enabled : SailM Bool) : SailME ε Bool) >>= next) := by
  refine wneE_congr (n := next false) (fun s off => ?_) h
  simp only [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk, EStateM.bind,
    liftM, monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map, EStateM.map, tlbOffRun off]

private theorem wneE_occ {ε : Type} (site : Nat) :
    ScopedWalkNoExplicitE (ε := ε) WalkOff (liftM (ArmFull.occLabel site)) :=
  wneE_lift (ScopedWalkNoExplicit.occLabel site) (keepsOcc site)

private theorem wneE_assert {ε : Type} (test : Bool) (msg : String) :
    ScopedWalkNoExplicitE (ε := ε) WalkOff (liftM (ArmFull.assert test msg)) :=
  wneE_lift (ScopedWalkNoExplicit.assert test msg) (keepsAssert test msg)

private theorem wneE_unknownBool {ε : Type} (label : ChoiceLabel) :
    ScopedWalkNoExplicitE (ε := ε) WalkOff (liftM (ArmFull.undefined_bool_at label ())) :=
  wneE_lift (wne_unknownBool label) (keepsOfFrame (S1WF.ArmFull.undefined_bool_at label ()))

private theorem wneE_unknownVec {ε : Type} (label : ChoiceLabel) (n : Nat) :
    ScopedWalkNoExplicitE (ε := ε) WalkOff (liftM (ArmFull.undefined_bitvector_at label n)) :=
  wneE_lift (wne_unknownVec label n) (keepsOfFrame (S1WF.ArmFull.undefined_bitvector_at label n))

private theorem wneE_unknownBoolSite {ε : Type} (site : Nat) :
    ScopedWalkNoExplicitE (ε := ε) WalkOff (do
      let label ← liftM (ArmFull.occLabel site)
      liftM (ArmFull.undefined_bool_at label ())) :=
  wneE_bind (wneE_occ site) fun label => wneE_unknownBool label

private theorem wneE_readReg {ε α : Type} (reg : RegisterRef Regs α) :
    ScopedWalkNoExplicitE (ε := ε) WalkOff (liftM (ArmFull.readReg reg : SailM α)) :=
  wneE_lift (wne_readReg reg) (keepsReadReg reg)

private theorem wneE_createTTEUpdate {ε α : Type} (acc : AccessDescriptor)
    (k : AccessDescriptor → SailME ε α)
    (hk : ∀ a, a.acctype = .AccessType_TTW → ScopedWalkNoExplicitE WalkOff (k a)) :
    ScopedWalkNoExplicitE WalkOff
      ((liftM (CreateAccDescTTEUpdate acc) : SailME ε AccessDescriptor) >>= k) := by
  refine wneE_bindWhen (reachable := fun a => a.acctype = .AccessType_TTW) ?_ ?_ hk
  · intro s t a _ h
    simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, ExceptT.run,
      Functor.map, EStateM.map] at h
    cases o : CreateAccDescTTEUpdate acc s with
    | error e u => rw [o] at h; cases h
    | ok a0 u => have hta := createAccDescTTEUpdate_acctype acc s a0 u o; rw [o] at h; cases h;
        exact hta
  · exact wneE_liftSnapshot (WalkEvents.ArmFull.Functions.CreateAccDescTTEUpdate acc)
      (S1WF.ArmFull.Functions.CreateAccDescTTEUpdate acc)

private theorem wneE_createS1TTW {ε α : Type} (tl : Bool) (vr : VARange) (acc : AccessDescriptor)
    (k : AccessDescriptor → SailME ε α)
    (hk : ∀ a, a.acctype = .AccessType_TTW → ScopedWalkNoExplicitE WalkOff (k a)) :
    ScopedWalkNoExplicitE WalkOff
      ((liftM (CreateAccDescS1TTW tl vr acc) : SailME ε AccessDescriptor) >>= k) := by
  refine wneE_bindWhen (reachable := fun a => a.acctype = .AccessType_TTW) ?_ ?_ hk
  · intro s t a _ h
    simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, ExceptT.run,
      Functor.map, EStateM.map] at h
    cases o : CreateAccDescS1TTW tl vr acc s with
    | error e u => rw [o] at h; cases h
    | ok a0 u => have hta := createAccDescS1TTW_acctype tl vr acc s a0 u o; rw [o] at h; cases h;
        exact hta
  · exact wneE_liftSnapshot (WalkEvents.ArmFull.Functions.CreateAccDescS1TTW tl vr acc)
      (S1WF.ArmFull.Functions.CreateAccDescS1TTW tl vr acc)

private theorem wneE_fetch {ε : Type} (ee : BitVec 1) (wa : AddressDescriptor)
    (acc : AccessDescriptor) (fault : FaultRecord) (n : Nat) (ti : TranslationInfo)
    (httw : acc.acctype = .AccessType_TTW) :
    ScopedWalkNoExplicitE (ε := ε) WalkOff (liftM (FetchDescriptor ee wa acc fault n ti)) :=
  wneE_lift (fetchDescriptor_ttw_walkNoExplicit ee wa acc fault n ti httw)
    (keepsWalkFetch ee wa acc fault n ti)

private theorem wneE_swap {ε : Type} {n : Nat} (f : FaultRecord) (old new : BitVec n)
    (ee : BitVec 1) (acc : AccessDescriptor) (ad : AddressDescriptor) (ti : TranslationInfo)
    (httw : acc.acctype = .AccessType_TTW) :
    ScopedWalkNoExplicitE (ε := ε) WalkOff (liftM (AArch64_MemSwapTableDesc f old new ee acc ad ti))
        :=
  wneE_lift (memSwap_ttw_walkNoExplicit f old new ee acc ad ti httw)
    (keepsWalkSwap f old new ee acc ad ti)

private theorem wneE_returnedFault {n : Nat} {α : Type} (fault : FaultRecord) (fallback : α) :
    ScopedWalkNoExplicitE WalkOff (do
      let address ← liftM (__UNKNOWN_AddressDescriptor ())
      let walk ← liftM (__UNKNOWN_TTWState ())
      let bits ← Sail.BitVec.castWidth <$> liftM (__UNKNOWN_bits n)
      ArmFull.SailME.throw (fault, address, walk, bits)
      pure fallback :
        SailME (FaultRecord × AddressDescriptor × TTWState × BitVec n) α) := by
  refine wneE_bind
      (wneE_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF)) fun _ =>
          ?_
  refine wneE_bind
      (wneE_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF)) fun _ =>
          ?_
  refine wneE_bind
      (wneE_map _
       (wneE_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF))) fun _ =>
       ?_
  exact wneE_bind (wneE_early _) (fun _ => wneE_pure _)

private theorem wneE_faultValue (n : Nat) (fault : FaultRecord) :
    ScopedWalkNoExplicitE WalkOff (do
      let address ← liftM (__UNKNOWN_AddressDescriptor ())
      let walk ← liftM (__UNKNOWN_TTWState ())
      let bits ← Sail.BitVec.castWidth <$> liftM (__UNKNOWN_bits n)
      pure (fault, address, walk, bits) :
        SailME (FaultRecord × AddressDescriptor × TTWState × BitVec n)
          (FaultRecord × AddressDescriptor × TTWState × BitVec n)) := by
  refine wneE_bind
      (wneE_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF)) fun _ =>
          ?_
  refine wneE_bind
      (wneE_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF)) fun _ =>
          ?_
  refine wneE_bind
      (wneE_map _
       (wneE_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF))) fun _ =>
       ?_
  exact wneE_pure _

private theorem s1RetryCond_wne (n : Nat) (state : S1Retry n) :
    ScopedWalkNoExplicitE WalkOff (s1_loop0_condition n state) := by
  rcases state with ⟨aligned, address, old, descType, fault, new, aarch64, s2Fault, skl, walk⟩
  exact wneE_pure (new == old)

private theorem s1TableCond_wne (n : Nat) (state : S1Table n) :
    ScopedWalkNoExplicitE WalkOff (s1_loop1_condition n state) := by
  rcases state with ⟨aligned, address, desc, descType, fault, aarch64, s2mro, skl, addrDesc, walk⟩
  exact wneE_pure (descType == DescriptorType.DescriptorType_Leaf)

private theorem s1RetryStep_wne (params : S1TTWParams) (va : BitVec 64) (acc : AccessDescriptor)
    (n : Nat) (table : FullAddress) (address : AddressDescriptor) (root : TTWState) (aligned : Bool)
    (values : S1Retry n) :
    ScopedWalkNoExplicitE WalkOff
        (s1_loop0_body params va .Regime_EL20 acc n table address root aligned values) :=
      by
  rcases values with ⟨a, oldAddress, desc, oldType, fault, newDesc, aarch64, s2fault, skl, state⟩
  unfold s1_loop0_body
  simp only []
  refine wneE_bind (wneE_liftSnapshot
    (WalkEvents.ArmFull.Functions.AArch64_DecodeDescriptorType n _ _ _ _ _)
    (S1WF.ArmFull.Functions.AArch64_DecodeDescriptorType n _ _ _ _ _)) fun kind => ?_
  refine wneE_bind ?_ (fun data => ?_)
  · cases kind
    case DescriptorType_Table =>
      simp only []
      refine wneE_bind (wneE_liftSnapshot
        (WalkEvents.ArmFull.Functions.AArch64_S1NextWalkStateTable n _ _ _ _ _)
        (S1WF.ArmFull.Functions.AArch64_S1NextWalkStateTable n _ _ _ _ _)) fun nextTable => ?_
      refine wneE_bind ?_ fun nextSkip => ?_
      · apply wneE_ite
        · intro _; exact wneE_bind (wneE_assert _ _) (fun _ => wneE_pure _)
        · exact fun _ => wneE_pure _
      refine wneE_bind
          (wneE_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF)) fun
              nextEntry => ?_
      refine wneE_bind
          (wneE_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF)) fun
              outOfRange => ?_
      refine wneE_bind ?_ (fun _ => wneE_pure _)
      apply wneE_ite
      · exact fun _ => wneE_returnedFault _ _
      · intro _
        refine wneE_bind ?_ fun updated => ?_
        · apply wneE_ite
          · intro _; exact wneE_bind (wneE_assert _ _) (fun _ => wneE_pure _)
          · exact fun _ => wneE_pure _
        refine wneE_bind ?_ fun blocked => ?_
        · apply wneE_ite
          · exact fun _ => wneE_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents)
              (by ev_known S1WF)
          · exact fun _ => wneE_pure _
        refine wneE_bind ?_ (fun _ => wneE_pure _)
        apply wneE_ite
        · exact fun _ => wneE_returnedFault _ _
        · exact fun _ => wneE_pure _
    case DescriptorType_Leaf =>
      simp only []
      exact wneE_bind (wneE_liftSnapshot
        (WalkEvents.ArmFull.Functions.AArch64_S1NextWalkStateLeaf n _ _ _ _ _ _)
        (S1WF.ArmFull.Functions.AArch64_S1NextWalkStateLeaf n _ _ _ _ _ _)) (fun _ => wneE_pure _)
    case DescriptorType_Invalid =>
      simp only []
      exact wneE_returnedFault _ _
  · rcases data with ⟨nextAddress, nextFault, nextDesc, nextSkl, nextState⟩
    simp only [show (Regime.Regime_EL20 == Regime.Regime_EL10) = false from rfl,
      Bool.false_eq_true, ite_false, pure_bind]
    refine wneE_bind ?_ (fun _ => wneE_pure _)
    apply wneE_ite
    · intro _
      refine wneE_bind ?_ fun _ => ?_
      · refine wneE_bind (wneE_occ _) fun label => ?_
        exact wneE_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF)
      refine wneE_createTTEUpdate _ _ fun access httw => ?_
      refine wneE_bind (wneE_assert _ _) fun _ => ?_
      refine wneE_bind (wneE_swap _ _ _ _ access _ _ httw) fun result => ?_
      apply wneE_ite
      · intro _; exact wneE_bind (wneE_returnedFault _ ()) (fun _ => wneE_pure _)
      · exact fun _ => wneE_pure _
    · exact fun _ => wneE_pure _

private theorem s1TableStep_wne (params : S1TTWParams) (va : BitVec 64) (acc : AccessDescriptor)
    (n : Nat) (root : TTWState) (values : S1Table n) :
    ScopedWalkNoExplicitE WalkOff (s1_loop1_body params va .Regime_EL20 acc n root values) := by
  rcases values with ⟨aligned, addr, desc, kind, fault, aarch64, s2mro, skl, walkAddress, walk⟩
  unfold s1_loop1_body
  simp only [show (Regime.Regime_EL20 == Regime.Regime_EL10) = false from rfl,
    Bool.false_eq_true, ite_false, pure_bind]
  refine wneE_createS1TTW _ _ _ _ fun access httw => ?_
  refine wneE_bind ?_ fun s2fault => ?_
  · refine wneE_bind (wneE_occ 1603) fun label => ?_
    exact wneE_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF)
  refine wneE_bind ?_ fun _ => ?_
  · refine wneE_bind (wneE_occ 1604) fun label => ?_
    exact wneE_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF)
  refine wneE_bind ?_ fun fetched => ?_
  · refine wneE_bind (wneE_assert _ _) fun _ => ?_
    exact wneE_bind (wneE_map _ (wneE_fetch _ _ access _ _ _ httw)) fun _ => wneE_pure _
  rcases fetched with ⟨nextAligned, descriptor, nextFault, nextAarch64, nextS2Fault, nextMro⟩
  simp only []
  refine wneE_bind ?_ (fun _ => wneE_pure _)
  apply wneE_ite
  · exact fun _ => wneE_returnedFault _ _
  · intro _
    refine wneE_bind ?_ fun newDescriptor => ?_
    · refine wneE_bind (wneE_occ 1605) fun label => ?_
      exact wneE_map _ (wneE_unknownVec label _)
    refine wneE_bind ?_ (fun _ => wneE_pure _)
    exact wneE_until 1048576 (s1_loop0_condition n) _ (s1RetryCond_wne n)
      (s1RetryStep_wne params va acc n addr walkAddress walk nextMro) _

private theorem s1Walk_wne (f : FaultRecord) (params : S1TTWParams) (va : BitVec 64)
    (acc : AccessDescriptor) (n : Nat) :
    ScopedWalkNoExplicit WalkOff (AArch64_S1Walk f params va .Regime_EL20 acc n) := by
  rw [show AArch64_S1Walk f params va .Regime_EL20 acc n = _ from
    funext (s1_source f params va .Regime_EL20 acc n)]
  apply wneE_run
  refine wneE_bind (wneE_unknownBoolSite 1591) fun aarch64 => ?_
  refine wneE_bind (wneE_unknownBoolSite 1592) fun aligned => ?_
  refine wneE_bind ?_ fun tlbContext => ?_
  · refine wneE_bind (wneE_occ 1593) fun label => ?_
    exact wneE_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF)
  refine wneE_bind ?_ fun tlbRecord => ?_
  · refine wneE_bind (wneE_occ 1594) fun label => ?_
    exact wneE_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF)
  apply wneE_falseTlb
  simp only [Bool.false_eq_true, ite_false, pure_bind,
    show (Regime.Regime_EL20 == Regime.Regime_EL10) = false from rfl]
  refine wneE_bind ?_ fun epd => ?_
  · apply wneE_ite
    · intro _
      exact wneE_bind
          (wneE_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF))
              (fun _ => wneE_pure _)
    · exact fun _ => wneE_pure _
  apply wneE_ite
  · exact fun _ => wneE_faultValue _ _
  · intro _
    refine wneE_bind
        (wneE_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF)) fun
            initial => ?_
    refine wneE_bind ?_ fun descriptor => ?_
    · refine wneE_bind (wneE_occ 1595) fun label => ?_
      exact wneE_map _ (wneE_unknownVec label _)
    refine wneE_bind ?_ fun initialAddress => ?_
    · refine wneE_bind (wneE_occ 1596) fun label => ?_
      exact wneE_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF)
    refine wneE_bind
        (wneE_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF)) fun
            mecid => ?_
    refine wneE_bind
        (wneE_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF)) fun
            enabled => ?_
    refine wneE_bind ?_ fun address => ?_
    · apply wneE_ite
      · intro _
        exact wneE_bind
            (wneE_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF))
                (fun _ => wneE_pure _)
      · exact fun _ => wneE_pure _
    refine wneE_bind ?_ fun kind => ?_
    · refine wneE_bind (wneE_occ 1597) fun label => ?_
      exact wneE_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF)
    refine wneE_bind
        (wneE_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF)) fun
            entry => ?_
    refine wneE_bind
        (wneE_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF)) fun
            badAddress => ?_
    apply wneE_ite
    · exact fun _ => wneE_faultValue _ _
    · intro _
      refine wneE_bind
        (wneE_until 1048576 (s1_loop1_condition n) _ (s1TableCond_wne n)
          (s1TableStep_wne params va acc n initial) _) fun final => ?_
      rcases final with ⟨_, _, descriptor, descType, fault, _, _, _, walkAddress, walk⟩
      simp only []
      refine wneE_bind
          (wneE_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF)) fun
              oa => ?_
      refine wneE_bind ?_ fun contiguousFault => ?_
      · apply wneE_ite
        · exact fun _ => wneE_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents)
            (by ev_known S1WF)
        · exact fun _ => wneE_pure _
      refine wneE_bind ?_ fun finalFault => ?_
      · apply wneE_ite
        · exact fun _ => wneE_pure _
        · intro _
          refine wneE_bind ?_ fun blocks => ?_
          · apply wneE_ite
            · exact fun _ => wneE_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents)
                (by ev_known S1WF)
            · exact fun _ => wneE_pure _
          apply wneE_ite
          · exact fun _ => wneE_pure _
          · intro _
            refine wneE_bind (wneE_assert _ _) fun _ => ?_
            refine wneE_bind
                (wneE_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF))
                    fun amec => ?_
            apply wneE_ite
            · exact fun _ => wneE_pure _
            · intro _
              refine wneE_bind
                  (wneE_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents)
                   (by ev_known S1WF)) fun badOutput => ?_
              apply wneE_ite
              · exact fun _ => wneE_pure _
              · intro _
                refine wneE_bind ?_ (fun _ => wneE_pure _)
                apply wneE_ite
                · intro _
                  refine wneE_bind ?_ (fun _ => wneE_pure _)
                  apply wneE_ite
                  · intro _
                    exact wneE_bind
                        (wneE_liftSnapshot (WalkEvents.ArmFull.Functions.__IMPDEF_boolean _)
                         (by ev_known S1WF))
                      (fun _ => wneE_pure _)
                  · exact fun _ => wneE_pure _
                · exact fun _ => wneE_pure _
      apply wneE_ite
      · exact fun _ => wneE_faultValue _ _
      · intro _
        rw [bind_assoc]
        apply wneE_falseTlb
        simp only [Bool.false_and, Bool.false_eq_true, ite_false, pure_bind]
        exact wneE_pure _

macro "wne_s1t_leaf" : tactic => `(tactic| first
  | with_reducible exact wneE_lift (s1Walk_wne _ _ _ _ _)
      (keepsOfFrame (S1WF.ArmFull.Functions.AArch64_S1Walk _ _ _ _ _ _))
  | with_reducible exact wneE_swap _ _ _ _ _ _ _ ‹_›
  | with_reducible exact wneE_occ _
  | with_reducible exact wneE_assert _ _
  | with_reducible exact wneE_readReg _
  | with_reducible exact wneE_unknownBool _
  | with_reducible exact wneE_unknownVec _ _
  | with_reducible exact wneE_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents)
      (by ev_known S1WF)
  | exact wneE_lift (s1Walk_wne _ _ _ _ _)
        (keepsOfFrame (S1WF.ArmFull.Functions.AArch64_S1Walk _ _ _ _ _ _))
  | exact wneE_swap _ _ _ _ _ _ _ ‹_›
  | exact wneE_occ _
  | exact wneE_assert _ _
  | exact wneE_readReg _
  | exact wneE_unknownBool _
  | exact wneE_unknownVec _ _
  | exact wneE_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF))

macro "wne_s1t_step" : tactic => `(tactic| repeat'
  first
  | (intro x)
  | ev_beta
  | ev_jp
  | ev_hyp
  | (ev_head Pure.pure; exact wneE_pure _)
  | (ev_head ArmFull.SailME.throw; exact wneE_early _)
  | (ev_head liftM; wne_s1t_leaf)
  | (ev_head Bind.bind; first
      | rw [pure_bind]
      | rw [if_neg Bool.false_ne_true]
      | (with_reducible refine wneE_createTTEUpdate _ _ fun _ _ => ?_)
      | (refine wneE_bind ?_ (fun _ => ?_)))
  | (ev_head ite; first
      | refine wneE_ite _ (fun h => absurd h (by decide)) (fun _ => ?_)
      | refine wneE_ite _ (fun _ => ?_) (fun h => absurd h (by decide))
      | refine wneE_ite _ (fun _ => ?_) (fun _ => ?_))
  | (ev_head Functor.map; refine wneE_map _ ?_)
  | (ev_head dite; split)
  | ev_casesOn
  | ev_cases)

private theorem s1TranslateBody_wne (va : BitVec 64) (aligned : Bool) (acc : AccessDescriptor)
    (params : S1TTWParams) (mn mx : Int) (state : _) :
    ScopedWalkNoExplicitE WalkOff
        (IsaWitness.Std.Translate.Loop.StageLoopBodies.s1_loop0_body .Regime_EL20 va aligned acc
         params mn mx state) :=
      by
  unfold IsaWitness.Std.Translate.Loop.StageLoopBodies.s1_loop0_body
  rw [show (Regime.Regime_EL20 == Regime.Regime_EL10) = false from rfl]
  wne_s1t_step

private theorem s1TranslateCond_wne (state : _) :
    ScopedWalkNoExplicitE WalkOff
        (IsaWitness.Std.Translate.Loop.StageLoopBodies.s1_loop0_condition state) :=
      by
  unfold IsaWitness.Std.Translate.Loop.StageLoopBodies.s1_loop0_condition
  wne_s1t_step

private theorem s1Translate_wne (f : FaultRecord) (va : BitVec 64) (aligned : Bool)
    (acc : AccessDescriptor) :
    ScopedWalkNoExplicit WalkOff (AArch64_S1Translate f .Regime_EL20 va aligned acc) := by
  rw [show AArch64_S1Translate f .Regime_EL20 va aligned acc = _ from
    funext (IsaWitness.Std.Translate.Loop.StageLoopBodies.s1_source f .Regime_EL20 va aligned acc)]
  apply wneE_run
  wne_s1t_step
  all_goals first
    | exact wneE_until _ _ _ s1TranslateCond_wne (s1TranslateBody_wne va aligned acc _ _ _) _
    | skip

private structure WSK {α : Type} (m : SailM α) : Prop where
  wn : ScopedWalkNoExplicit TScope m
  ks : KeepsScope TScope m

private theorem WSK.pure {α : Type} (a : α) : WSK (Pure.pure a : SailM α) :=
  ⟨ScopedWalkNoExplicit.pure a, (scopedPure a).2⟩

private theorem WSK.bind {α β : Type} {m : SailM α} {k : α → SailM β} (h : WSK m)
    (next : ∀ a, WSK (k a)) :
    WSK (m >>= k) :=
  ⟨ScopedWalkNoExplicit.bind h.wn h.ks (fun a => (next a).wn),
   keepsScopeBind h.ks (fun a => (next a).ks)⟩

private theorem WSK.bindWhen {α β : Type} {m : SailM α} {k : α → SailM β} {reachable : α → Prop}
    (project : ∀ {s t : State} {a : α}, TScope s → m s = .ok a t → reachable a ∧ TScope t)
    (h : WSK m) (next : ∀ a, reachable a → WSK (k a)) : WSK (m >>= k) :=
  ⟨ScopedWalkNoExplicit.bindWhen project h.wn (fun a r => (next a r).wn),
   fun {s t v} hs ran => by
     obtain ⟨a, mid, r1, r2⟩ := bind_ok ran
     obtain ⟨ra, hm⟩ := project hs r1
     exact (next a ra).ks hm r2⟩

private theorem WSK.ite {α : Type} (c : Prop) [Decidable c] {a b : SailM α}
    (ha : c → WSK a) (hb : ¬ c → WSK b) : WSK (if c then a else b) := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

macro "wsk_step" : tactic => `(tactic| repeat'
  first
  | (intro x)
  | ev_beta
  | ev_jp
  | ev_hyp
  | (ev_head Pure.pure; exact WSK.pure _)
  | (ev_head Bind.bind; first
      | rw [pure_bind]
      | refine WSK.bind ?_ (fun _ => ?_))
  | (ev_head ite; first
      | rw [if_neg Bool.false_ne_true]
      | refine WSK.ite _ (fun _ => ?_) (fun _ => ?_))
  | (ev_head ArmFull.readReg; exact ⟨wne_readReg _, keepsReadRegAny _⟩)
  | (ev_head ArmFull.occLabel; exact ⟨ScopedWalkNoExplicit.occLabel _, keepsT (S1WF.ArmFull.occLabel _)⟩)
  | (ev_head ArmFull.undefined_bool_at; exact ⟨wne_unknownBool _, keepsT (S1WF.ArmFull.undefined_bool_at _ _)⟩)
  | (ev_head ArmFull.assert; exact ⟨ScopedWalkNoExplicit.assert _ _, keepsAssertT _ _⟩)
  | (ev_head SPEStartCounter; exact ⟨ScopedWalkNoExplicit.of_preserves_events (speStart_events _), skSpeStart.ks⟩)
  | (ev_head SPEStopCounter; exact ⟨ScopedWalkNoExplicit.of_preserves_events (speStop_events (Int.ofNat _)), skSpeStop.ks⟩)
  | (ev_head start_translation; exact ⟨wne_startTranslation _, keepsT (S1WF.ArmFull.Functions.start_translation _)⟩)
  | (ev_head end_translation; exact ⟨wne_endTranslation _, keepsT (S1WF.ArmFull.Functions.end_translation _)⟩)
  | (ev_head AArch64_CheckDebug; exact ⟨ScopedWalkNoExplicit.of_preserves_events (checkDebug_events _ _ _), (skCheckDebug _ _ _).ks⟩)
  | (ev_head AArch64_S1Translate; exact ⟨ScopedWalkNoExplicit.mono (fun _ hs => hs.1) (s1Translate_wne _ _ _ _), keepsT (stageOne_snapshot _ _ _ _ _)⟩)
  | ev_casesOn
  | ev_cases
  | exact ⟨ScopedWalkNoExplicit.of_preserves_events (by ev_known IsaWitness.Std.Leak.WalkEvents),
           keepsT (by ev_known S1WF)⟩)

private theorem fullTranslate_wsk (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool)
    (el : acc.el = EL0) :
    WSK (AArch64_FullTranslate va acc aligned) := by
  unfold AArch64_FullTranslate
  refine WSK.bind ?_ (fun _ => ?_)
  · wsk_step
  refine WSK.bindWhen (reachable := fun r => r = .Regime_EL20)
      (fun hs ran => regimeStep acc el hs ran)
    ⟨ScopedWalkNoExplicit.of_preserves_events (WalkEvents.ArmFull.Functions.TranslationRegime _),
     keepsT (S1WF.ArmFull.Functions.TranslationRegime _)⟩ ?_
  rintro _ rfl
  rw [show (Regime.Regime_EL20 == Regime.Regime_EL10) = false from rfl]
  wsk_step

private theorem translateAddress_wsk (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool)
    (size : Int)
    (el : acc.el = EL0) :
    WSK (AArch64_TranslateAddress va acc aligned size) := by
  unfold AArch64_TranslateAddress
  refine WSK.bind ?_ (fun _ => ?_)
  · wsk_step
  ev_jp
  rotate_left
  · wsk_step
  refine WSK.bindWhen (reachable := fun r => r = .Regime_EL20)
      (fun hs ran => regimeStep acc el hs ran)
    ⟨ScopedWalkNoExplicit.of_preserves_events (WalkEvents.ArmFull.Functions.TranslationRegime _),
     keepsT (S1WF.ArmFull.Functions.TranslationRegime _)⟩ ?_
  rintro _ rfl
  refine WSK.bind ?_ (fun _ => ?_)
  · wsk_step
  refine WSK.bind ?_ (fun _ => ?_)
  · wsk_step
  refine WSK.bind (fullTranslate_wsk va acc aligned el) (fun _ => ?_)
  refine WSK.bind ?_ (fun _ => ?_)
  · wsk_step
  refine WSK.bindWhen (reachable := fun b => b = false) ?_ ?_ ?_
  · intro s t a hs ran
    simp only [Bind.bind, EStateM.bind, rmeOffRun hs.1, Pure.pure, EStateM.pure, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte] at ran
    cases ran
    exact ⟨rfl, hs⟩
  · refine ⟨ScopedWalkNoExplicit.congr (n := (Pure.pure false : SailM Bool))
      (fun s hs => by
        simp only [Bind.bind, EStateM.bind, rmeOffRun hs.1, Pure.pure, EStateM.pure, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte])
      (ScopedWalkNoExplicit.pure false),
      fun hs ran => by
        simp only [Bind.bind, EStateM.bind, rmeOffRun hs.1, Pure.pure, EStateM.pure, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte] at ran
        cases ran; exact hs⟩
  rintro _ rfl
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  wsk_step

@[expose] public section

namespace IsaWitness.Std.Leak

/-- Under the release walk controls (`EL2&0`, `TLB off`, `RME off`, `MDE = HDE = 0`), every event
emitted by `AArch64_TranslateAddress` for an EL0 access satisfies `NonGicNonExplicit` (either a
GIC MMIO read or a non-explicit event with empty `dataVATrace`). -/
theorem translateAddress_nonGicNonExplicit (va : BitVec 64) (acc : AccessDescriptor)
    (aligned : Bool) (size : Int) (el : acc.el = EL0)
    (s u : State) (ad : AddressDescriptor)
    (htlb : Register.__tlb_enabled.get s.regs = false)
    (hrme : featureAt s.regs .FEAT_RME = false)
    (hreg : IsaWitness.Std.Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1)
    (hrun : AArch64_TranslateAddress va acc aligned size s = .ok ad u) :
    EventsPrefix s u ∧ ∀ e ∈ eventDelta s u, NonGicNonExplicit e :=
  (translateAddress_wsk va acc aligned size el).wn s ad u ⟨⟨htlb, hrme⟩, hreg, hmde, hhde⟩ hrun


end IsaWitness.Std.Leak
end
end
