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
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.SveWalkFacts
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.SveWalkFacts
public import IsaWitness.ModelIface.Step.Shims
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

private theorem wv3E_liftSnapshot {ε α : Type} {m : SailM α}
    (hev : Preserves eventsObs m) (hsnap : Preserves walkSnapshot m) :
    ScopedWalkQuietV3E (ε := ε) WalkOff (liftM m) :=
  wv3E_lift (ScopedWalkQuietV3.of_preserves_events hev) (keepsOfFrame hsnap)

private theorem wv3E_falseTlb {ε α : Type} (next : Bool → SailME ε α)
    (h : ScopedWalkQuietV3E WalkOff (next false)) :
    ScopedWalkQuietV3E WalkOff
      ((liftM (ArmFull.readReg Register.__tlb_enabled : SailM Bool) : SailME ε Bool) >>= next) := by
  refine wv3E_congr (n := next false) (fun s off => ?_) h
  simp only [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk, EStateM.bind,
    liftM, monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map, EStateM.map, tlbOffRun off]

private theorem wv3E_occ {ε : Type} (site : Nat) :
    ScopedWalkQuietV3E (ε := ε) WalkOff (liftM (ArmFull.occLabel site)) :=
  wv3E_lift (ScopedWalkQuietV3.occLabel site) (keepsOcc site)

private theorem wv3E_assert {ε : Type} (test : Bool) (msg : String) :
    ScopedWalkQuietV3E (ε := ε) WalkOff (liftM (ArmFull.assert test msg)) :=
  wv3E_lift (ScopedWalkQuietV3.assert test msg) (keepsAssert test msg)

private theorem wv3E_unknownBool {ε : Type} (label : ChoiceLabel) :
    ScopedWalkQuietV3E (ε := ε) WalkOff (liftM (ArmFull.undefined_bool_at label ())) :=
  wv3E_lift (wv3_unknownBool label) (keepsOfFrame (S1WF.ArmFull.undefined_bool_at label ()))

private theorem wv3E_unknownVec {ε : Type} (label : ChoiceLabel) (n : Nat) :
    ScopedWalkQuietV3E (ε := ε) WalkOff (liftM (ArmFull.undefined_bitvector_at label n)) :=
  wv3E_lift (wv3_unknownVec label n) (keepsOfFrame (S1WF.ArmFull.undefined_bitvector_at label n))

private theorem wv3E_unknownBoolSite {ε : Type} (site : Nat) :
    ScopedWalkQuietV3E (ε := ε) WalkOff (do
      let label ← liftM (ArmFull.occLabel site)
      liftM (ArmFull.undefined_bool_at label ())) :=
  wv3E_bind (wv3E_occ site) fun label => wv3E_unknownBool label

private theorem wv3E_readReg {ε α : Type} (reg : RegisterRef Regs α) :
    ScopedWalkQuietV3E (ε := ε) WalkOff (liftM (ArmFull.readReg reg : SailM α)) :=
  wv3E_lift (wv3_readReg reg) (keepsReadReg reg)

private theorem wv3E_createTTEUpdate {ε α : Type} (acc : AccessDescriptor)
    (k : AccessDescriptor → SailME ε α)
    (hk : ∀ a, a.acctype = .AccessType_TTW → ScopedWalkQuietV3E WalkOff (k a)) :
    ScopedWalkQuietV3E WalkOff
      ((liftM (CreateAccDescTTEUpdate acc) : SailME ε AccessDescriptor) >>= k) := by
  refine wv3E_bindWhen (reachable := fun a => a.acctype = .AccessType_TTW) ?_ ?_ hk
  · intro s t a _ h
    simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, ExceptT.run,
      Functor.map, EStateM.map] at h
    cases o : CreateAccDescTTEUpdate acc s with
    | error e u => rw [o] at h; cases h
    | ok a0 u => have hta := createAccDescTTEUpdate_acctype acc s a0 u o; rw [o] at h; cases h;
        exact hta
  · exact wv3E_liftSnapshot (WalkEvents.ArmFull.Functions.CreateAccDescTTEUpdate acc)
      (S1WF.ArmFull.Functions.CreateAccDescTTEUpdate acc)

private theorem wv3E_createS1TTW {ε α : Type} (tl : Bool) (vr : VARange) (acc : AccessDescriptor)
    (k : AccessDescriptor → SailME ε α)
    (hk : ∀ a, a.acctype = .AccessType_TTW → ScopedWalkQuietV3E WalkOff (k a)) :
    ScopedWalkQuietV3E WalkOff
      ((liftM (CreateAccDescS1TTW tl vr acc) : SailME ε AccessDescriptor) >>= k) := by
  refine wv3E_bindWhen (reachable := fun a => a.acctype = .AccessType_TTW) ?_ ?_ hk
  · intro s t a _ h
    simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, ExceptT.run,
      Functor.map, EStateM.map] at h
    cases o : CreateAccDescS1TTW tl vr acc s with
    | error e u => rw [o] at h; cases h
    | ok a0 u => have hta := createAccDescS1TTW_acctype tl vr acc s a0 u o; rw [o] at h; cases h;
        exact hta
  · exact wv3E_liftSnapshot (WalkEvents.ArmFull.Functions.CreateAccDescS1TTW tl vr acc)
      (S1WF.ArmFull.Functions.CreateAccDescS1TTW tl vr acc)

private theorem wv3E_fetch {ε : Type} (ee : BitVec 1) (wa : AddressDescriptor)
    (acc : AccessDescriptor) (fault : FaultRecord) (n : Nat) (ti : TranslationInfo)
    (httw : acc.acctype = .AccessType_TTW) :
    ScopedWalkQuietV3E (ε := ε) WalkOff (liftM (FetchDescriptor ee wa acc fault n ti)) :=
  wv3E_lift (fetchDescriptor_ttw_walkQuietV3 ee wa acc fault n ti httw)
    (keepsWalkFetch ee wa acc fault n ti)

private theorem wv3E_swap {ε : Type} {n : Nat} (f : FaultRecord) (old new : BitVec n)
    (ee : BitVec 1) (acc : AccessDescriptor) (ad : AddressDescriptor) (ti : TranslationInfo)
    (httw : acc.acctype = .AccessType_TTW) :
    ScopedWalkQuietV3E (ε := ε) WalkOff (liftM (AArch64_MemSwapTableDesc f old new ee acc ad ti)) :=
  wv3E_lift (memSwap_ttw_walkQuietV3 f old new ee acc ad ti httw)
    (keepsWalkSwap f old new ee acc ad ti)

private theorem wv3E_returnedFault {n : Nat} {α : Type} (fault : FaultRecord) (fallback : α) :
    ScopedWalkQuietV3E WalkOff (do
      let address ← liftM (__UNKNOWN_AddressDescriptor ())
      let walk ← liftM (__UNKNOWN_TTWState ())
      let bits ← Sail.BitVec.castWidth <$> liftM (__UNKNOWN_bits n)
      ArmFull.SailME.throw (fault, address, walk, bits)
      pure fallback :
        SailME (FaultRecord × AddressDescriptor × TTWState × BitVec n) α) := by
  refine wv3E_bind
      (wv3E_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF)) fun _ =>
          ?_
  refine wv3E_bind
      (wv3E_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF)) fun _ =>
          ?_
  refine wv3E_bind
      (wv3E_map _
       (wv3E_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF))) fun _ =>
       ?_
  exact wv3E_bind (wv3E_early _) (fun _ => wv3E_pure _)

private theorem wv3E_faultValue (n : Nat) (fault : FaultRecord) :
    ScopedWalkQuietV3E WalkOff (do
      let address ← liftM (__UNKNOWN_AddressDescriptor ())
      let walk ← liftM (__UNKNOWN_TTWState ())
      let bits ← Sail.BitVec.castWidth <$> liftM (__UNKNOWN_bits n)
      pure (fault, address, walk, bits) :
        SailME (FaultRecord × AddressDescriptor × TTWState × BitVec n)
          (FaultRecord × AddressDescriptor × TTWState × BitVec n)) := by
  refine wv3E_bind
      (wv3E_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF)) fun _ =>
          ?_
  refine wv3E_bind
      (wv3E_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF)) fun _ =>
          ?_
  refine wv3E_bind
      (wv3E_map _
       (wv3E_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF))) fun _ =>
       ?_
  exact wv3E_pure _

private theorem s1RetryCond_wne (n : Nat) (state : S1Retry n) :
    ScopedWalkQuietV3E WalkOff (s1_loop0_condition n state) := by
  rcases state with ⟨aligned, address, old, descType, fault, new, aarch64, s2Fault, skl, walk⟩
  exact wv3E_pure (new == old)

private theorem s1TableCond_wne (n : Nat) (state : S1Table n) :
    ScopedWalkQuietV3E WalkOff (s1_loop1_condition n state) := by
  rcases state with ⟨aligned, address, desc, descType, fault, aarch64, s2mro, skl, addrDesc, walk⟩
  exact wv3E_pure (descType == DescriptorType.DescriptorType_Leaf)

private theorem s1RetryStep_wne (params : S1TTWParams) (va : BitVec 64) (acc : AccessDescriptor)
    (n : Nat) (table : FullAddress) (address : AddressDescriptor) (root : TTWState) (aligned : Bool)
    (values : S1Retry n) :
    ScopedWalkQuietV3E WalkOff
        (s1_loop0_body params va .Regime_EL20 acc n table address root aligned values) :=
      by
  rcases values with ⟨a, oldAddress, desc, oldType, fault, newDesc, aarch64, s2fault, skl, state⟩
  unfold s1_loop0_body
  simp only []
  refine wv3E_bind (wv3E_liftSnapshot
    (WalkEvents.ArmFull.Functions.AArch64_DecodeDescriptorType n _ _ _ _ _)
    (S1WF.ArmFull.Functions.AArch64_DecodeDescriptorType n _ _ _ _ _)) fun kind => ?_
  refine wv3E_bind ?_ (fun data => ?_)
  · cases kind
    case DescriptorType_Table =>
      simp only []
      refine wv3E_bind (wv3E_liftSnapshot
        (WalkEvents.ArmFull.Functions.AArch64_S1NextWalkStateTable n _ _ _ _ _)
        (S1WF.ArmFull.Functions.AArch64_S1NextWalkStateTable n _ _ _ _ _)) fun nextTable => ?_
      refine wv3E_bind ?_ fun nextSkip => ?_
      · apply wv3E_ite
        · intro _; exact wv3E_bind (wv3E_assert _ _) (fun _ => wv3E_pure _)
        · exact fun _ => wv3E_pure _
      refine wv3E_bind
          (wv3E_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF)) fun
              nextEntry => ?_
      refine wv3E_bind
          (wv3E_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF)) fun
              outOfRange => ?_
      refine wv3E_bind ?_ (fun _ => wv3E_pure _)
      apply wv3E_ite
      · exact fun _ => wv3E_returnedFault _ _
      · intro _
        refine wv3E_bind ?_ fun updated => ?_
        · apply wv3E_ite
          · intro _; exact wv3E_bind (wv3E_assert _ _) (fun _ => wv3E_pure _)
          · exact fun _ => wv3E_pure _
        refine wv3E_bind ?_ fun blocked => ?_
        · apply wv3E_ite
          · exact fun _ => wv3E_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents)
              (by ev_known S1WF)
          · exact fun _ => wv3E_pure _
        refine wv3E_bind ?_ (fun _ => wv3E_pure _)
        apply wv3E_ite
        · exact fun _ => wv3E_returnedFault _ _
        · exact fun _ => wv3E_pure _
    case DescriptorType_Leaf =>
      simp only []
      exact wv3E_bind (wv3E_liftSnapshot
        (WalkEvents.ArmFull.Functions.AArch64_S1NextWalkStateLeaf n _ _ _ _ _ _)
        (S1WF.ArmFull.Functions.AArch64_S1NextWalkStateLeaf n _ _ _ _ _ _)) (fun _ => wv3E_pure _)
    case DescriptorType_Invalid =>
      simp only []
      exact wv3E_returnedFault _ _
  · rcases data with ⟨nextAddress, nextFault, nextDesc, nextSkl, nextState⟩
    simp only [show (Regime.Regime_EL20 == Regime.Regime_EL10) = false from rfl,
      Bool.false_eq_true, ite_false, pure_bind]
    refine wv3E_bind ?_ (fun _ => wv3E_pure _)
    apply wv3E_ite
    · intro _
      refine wv3E_bind ?_ fun _ => ?_
      · refine wv3E_bind (wv3E_occ _) fun label => ?_
        exact wv3E_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF)
      refine wv3E_createTTEUpdate _ _ fun access httw => ?_
      refine wv3E_bind (wv3E_assert _ _) fun _ => ?_
      refine wv3E_bind (wv3E_swap _ _ _ _ access _ _ httw) fun result => ?_
      apply wv3E_ite
      · intro _; exact wv3E_bind (wv3E_returnedFault _ ()) (fun _ => wv3E_pure _)
      · exact fun _ => wv3E_pure _
    · exact fun _ => wv3E_pure _

private theorem s1TableStep_wne (params : S1TTWParams) (va : BitVec 64) (acc : AccessDescriptor)
    (n : Nat) (root : TTWState) (values : S1Table n) :
    ScopedWalkQuietV3E WalkOff (s1_loop1_body params va .Regime_EL20 acc n root values) := by
  rcases values with ⟨aligned, addr, desc, kind, fault, aarch64, s2mro, skl, walkAddress, walk⟩
  unfold s1_loop1_body
  simp only [show (Regime.Regime_EL20 == Regime.Regime_EL10) = false from rfl,
    Bool.false_eq_true, ite_false, pure_bind]
  refine wv3E_createS1TTW _ _ _ _ fun access httw => ?_
  refine wv3E_bind ?_ fun s2fault => ?_
  · refine wv3E_bind (wv3E_occ 1603) fun label => ?_
    exact wv3E_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF)
  refine wv3E_bind ?_ fun _ => ?_
  · refine wv3E_bind (wv3E_occ 1604) fun label => ?_
    exact wv3E_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF)
  refine wv3E_bind ?_ fun fetched => ?_
  · refine wv3E_bind (wv3E_assert _ _) fun _ => ?_
    exact wv3E_bind (wv3E_map _ (wv3E_fetch _ _ access _ _ _ httw)) fun _ => wv3E_pure _
  rcases fetched with ⟨nextAligned, descriptor, nextFault, nextAarch64, nextS2Fault, nextMro⟩
  simp only []
  refine wv3E_bind ?_ (fun _ => wv3E_pure _)
  apply wv3E_ite
  · exact fun _ => wv3E_returnedFault _ _
  · intro _
    refine wv3E_bind ?_ fun newDescriptor => ?_
    · refine wv3E_bind (wv3E_occ 1605) fun label => ?_
      exact wv3E_map _ (wv3E_unknownVec label _)
    refine wv3E_bind ?_ (fun _ => wv3E_pure _)
    exact wv3E_until 1048576 (s1_loop0_condition n) _ (s1RetryCond_wne n)
      (s1RetryStep_wne params va acc n addr walkAddress walk nextMro) _

private theorem s1Walk_wne (f : FaultRecord) (params : S1TTWParams) (va : BitVec 64)
    (acc : AccessDescriptor) (n : Nat) :
    ScopedWalkQuietV3 WalkOff (AArch64_S1Walk f params va .Regime_EL20 acc n) := by
  rw [show AArch64_S1Walk f params va .Regime_EL20 acc n = _ from
    funext (s1_source f params va .Regime_EL20 acc n)]
  apply wv3E_run
  refine wv3E_bind (wv3E_unknownBoolSite 1591) fun aarch64 => ?_
  refine wv3E_bind (wv3E_unknownBoolSite 1592) fun aligned => ?_
  refine wv3E_bind ?_ fun tlbContext => ?_
  · refine wv3E_bind (wv3E_occ 1593) fun label => ?_
    exact wv3E_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF)
  refine wv3E_bind ?_ fun tlbRecord => ?_
  · refine wv3E_bind (wv3E_occ 1594) fun label => ?_
    exact wv3E_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF)
  apply wv3E_falseTlb
  simp only [Bool.false_eq_true, ite_false, pure_bind,
    show (Regime.Regime_EL20 == Regime.Regime_EL10) = false from rfl]
  refine wv3E_bind ?_ fun epd => ?_
  · apply wv3E_ite
    · intro _
      exact wv3E_bind
          (wv3E_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF))
              (fun _ => wv3E_pure _)
    · exact fun _ => wv3E_pure _
  apply wv3E_ite
  · exact fun _ => wv3E_faultValue _ _
  · intro _
    refine wv3E_bind
        (wv3E_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF)) fun
            initial => ?_
    refine wv3E_bind ?_ fun descriptor => ?_
    · refine wv3E_bind (wv3E_occ 1595) fun label => ?_
      exact wv3E_map _ (wv3E_unknownVec label _)
    refine wv3E_bind ?_ fun initialAddress => ?_
    · refine wv3E_bind (wv3E_occ 1596) fun label => ?_
      exact wv3E_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF)
    refine wv3E_bind
        (wv3E_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF)) fun
            mecid => ?_
    refine wv3E_bind
        (wv3E_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF)) fun
            enabled => ?_
    refine wv3E_bind ?_ fun address => ?_
    · apply wv3E_ite
      · intro _
        exact wv3E_bind
            (wv3E_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF))
                (fun _ => wv3E_pure _)
      · exact fun _ => wv3E_pure _
    refine wv3E_bind ?_ fun kind => ?_
    · refine wv3E_bind (wv3E_occ 1597) fun label => ?_
      exact wv3E_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF)
    refine wv3E_bind
        (wv3E_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF)) fun
            entry => ?_
    refine wv3E_bind
        (wv3E_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF)) fun
            badAddress => ?_
    apply wv3E_ite
    · exact fun _ => wv3E_faultValue _ _
    · intro _
      refine wv3E_bind
        (wv3E_until 1048576 (s1_loop1_condition n) _ (s1TableCond_wne n)
          (s1TableStep_wne params va acc n initial) _) fun final => ?_
      rcases final with ⟨_, _, descriptor, descType, fault, _, _, _, walkAddress, walk⟩
      simp only []
      refine wv3E_bind
          (wv3E_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF)) fun
              oa => ?_
      refine wv3E_bind ?_ fun contiguousFault => ?_
      · apply wv3E_ite
        · exact fun _ => wv3E_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents)
            (by ev_known S1WF)
        · exact fun _ => wv3E_pure _
      refine wv3E_bind ?_ fun finalFault => ?_
      · apply wv3E_ite
        · exact fun _ => wv3E_pure _
        · intro _
          refine wv3E_bind ?_ fun blocks => ?_
          · apply wv3E_ite
            · exact fun _ => wv3E_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents)
                (by ev_known S1WF)
            · exact fun _ => wv3E_pure _
          apply wv3E_ite
          · exact fun _ => wv3E_pure _
          · intro _
            refine wv3E_bind (wv3E_assert _ _) fun _ => ?_
            refine wv3E_bind
                (wv3E_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF))
                    fun amec => ?_
            apply wv3E_ite
            · exact fun _ => wv3E_pure _
            · intro _
              refine wv3E_bind
                  (wv3E_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents)
                   (by ev_known S1WF)) fun badOutput => ?_
              apply wv3E_ite
              · exact fun _ => wv3E_pure _
              · intro _
                refine wv3E_bind ?_ (fun _ => wv3E_pure _)
                apply wv3E_ite
                · intro _
                  refine wv3E_bind ?_ (fun _ => wv3E_pure _)
                  apply wv3E_ite
                  · intro _
                    exact wv3E_bind
                        (wv3E_liftSnapshot (WalkEvents.ArmFull.Functions.__IMPDEF_boolean _)
                         (by ev_known S1WF))
                      (fun _ => wv3E_pure _)
                  · exact fun _ => wv3E_pure _
                · exact fun _ => wv3E_pure _
      apply wv3E_ite
      · exact fun _ => wv3E_faultValue _ _
      · intro _
        rw [bind_assoc]
        apply wv3E_falseTlb
        simp only [Bool.false_and, Bool.false_eq_true, ite_false, pure_bind]
        exact wv3E_pure _

end
