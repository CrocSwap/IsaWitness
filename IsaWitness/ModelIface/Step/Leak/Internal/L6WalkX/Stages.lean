/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.L6WalkX.Facts
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_BlocknTFaults
public import
  IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_ContiguousBitFaults
public import
  IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_DecodeDescriptorType
public import
  IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_GenerateDebugExceptions
public import
  IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_GenerateDebugExceptionsFrom
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_GetS1TTWParams
public import
  IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_GetTranslationStartInfo
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_MaxTxSZ
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_OAOutOfRange
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_S1AMECFault
public import
  IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_S1CheckPermissions
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_S1DCacheEnabled
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_S1DisabledOutput
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_S1EPD
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_S1Enabled
public import
  IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_S1HasAlignmentFault
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_S1ICacheEnabled
public import
  IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_S1InitialTTWState
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_S1MinTxSZ
public import
  IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_S1NextWalkStateLeaf
public import
  IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_S1NextWalkStateTable
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_S1OutputMECID
public import
  IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_S1SLTTEntryAddress
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_S1TxSZFaults
public import
  IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_SettingAccessFlagPermitted
public import
  IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_SettingDirtyStatePermitted
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_TTEntryAddress
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_TTWalkMECID
public import
  IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.ConstrainUnpredictableBool
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.ContiguousSize
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.CreateAccDescS1TTW
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.CreateAccDescTTEUpdate
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.CreateAddressDescriptor
public import
  IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.CreateFaultyAddressDescriptor
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.CurrentSecurityState
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.EL2Enabled
public import
  IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.HaltOnBreakpointOrWatchpoint
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.HaltingAllowed
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.HaveMTE2Ext
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.HaveRME
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.HaveSVE
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.HaveTME
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.NoFault__1
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.NormalNCMemAttr
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.S1TLBLookup
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.SetInGuardedPage
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.StageOA
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.TranslationRegime
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.__IMPDEF_boolean
public import
  IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.__UNKNOWN_AddressDescriptor
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.__UNKNOWN_TTWState
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.__UNKNOWN_bits
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.checkDebug_events
public import
  IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.createAccDescExLDST_events
public import
  IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.s1CheckPermissions_events
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.speStart_events
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.speStop_events
public import
  IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.undefined_AccessDescriptor
public import
  IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.undefined_AddressDescriptor
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.undefined_DescriptorType
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.undefined_FaultRecord
public import
  IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.undefined_MemoryAttributes
public import
  IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.undefined_PhysMemRetStatus
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.undefined_SecurityState
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.undefined_TLBContext
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.undefined_TLBLine
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.undefined_TLBRecord
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.undefined_TTWState
@[expose] public noncomputable section
variable [IsaWitness.ModelIface.Step.StepFacts]
set_option linter.unusedSectionVars false
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Leak IsaWitness.Std.Kit.Closure
open IsaWitness.Std.UserView.Decode.CacheWalk
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.Leak.WalkLoopBodies
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem wxE_liftSnapshot {ε α : Type} {m : SailM α}
    (hev : Preserves eventsObs m) (hsnap : Preserves walkSnapshot m) :
    ScopedWalkQuietXE (ε := ε) WalkOff (liftM m) :=
  wxE_lift (ScopedWalkQuietX.of_preserves_events hev) (keepsOfFrame hsnap)

theorem wxE_falseTlb {ε α : Type} (next : Bool → SailME ε α)
    (h : ScopedWalkQuietXE WalkOff (next false)) :
    ScopedWalkQuietXE WalkOff
      ((liftM (ArmFull.readReg Register.__tlb_enabled : SailM Bool) : SailME ε Bool) >>= next) := by
  refine wxE_congr (n := next false) (fun s off => ?_) h
  simp only [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk, EStateM.bind,
    liftM, monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map, EStateM.map, tlbOffRun off]

theorem wxE_occ {ε : Type} (site : Nat) :
    ScopedWalkQuietXE (ε := ε) WalkOff (liftM (ArmFull.occLabel site)) :=
  wxE_lift (ScopedWalkQuietX.occLabel site) (keepsOcc site)

theorem wxE_assert {ε : Type} (test : Bool) (msg : String) :
    ScopedWalkQuietXE (ε := ε) WalkOff (liftM (ArmFull.assert test msg)) :=
  wxE_lift (ScopedWalkQuietX.assert test msg) (keepsAssert test msg)

theorem wxE_unknownBool {ε : Type} (label : ChoiceLabel) :
    ScopedWalkQuietXE (ε := ε) WalkOff (liftM (ArmFull.undefined_bool_at label ())) :=
  wxE_lift (wx_unknownBool label) (keepsOfFrame (S1WF.ArmFull.undefined_bool_at label ()))

theorem wxE_unknownVec {ε : Type} (label : ChoiceLabel) (n : Nat) :
    ScopedWalkQuietXE (ε := ε) WalkOff (liftM (ArmFull.undefined_bitvector_at label n)) :=
  wxE_lift (wx_unknownVec label n) (keepsOfFrame (S1WF.ArmFull.undefined_bitvector_at label n))

theorem wxE_unknownBoolSite {ε : Type} (site : Nat) :
    ScopedWalkQuietXE (ε := ε) WalkOff (do
      let label ← liftM (ArmFull.occLabel site)
      liftM (ArmFull.undefined_bool_at label ())) :=
  wxE_bind (wxE_occ site) fun label => wxE_unknownBool label

theorem wxE_readReg {ε α : Type} (reg : RegisterRef Regs α) :
    ScopedWalkQuietXE (ε := ε) WalkOff (liftM (ArmFull.readReg reg : SailM α)) :=
  wxE_lift (wx_readReg reg) (keepsReadReg reg)

theorem wxE_createTTEUpdate {ε α : Type} (acc : AccessDescriptor)
    (k : AccessDescriptor → SailME ε α)
    (hk : ∀ a, a.acctype = .AccessType_TTW → ScopedWalkQuietXE WalkOff (k a)) :
    ScopedWalkQuietXE WalkOff
      ((liftM (CreateAccDescTTEUpdate acc) : SailME ε AccessDescriptor) >>= k) := by
  refine wxE_bindWhen (reachable := fun a => a.acctype = .AccessType_TTW) ?_ ?_ hk
  · intro s t a _ h
    simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, ExceptT.run,
      Functor.map, EStateM.map] at h
    cases o : CreateAccDescTTEUpdate acc s with
    | error e u => rw [o] at h; cases h
    | ok a0 u =>
      have hta := createAccDescTTEUpdate_acctype acc s a0 u o
      rw [o] at h
      cases h
      exact hta
  · exact wxE_liftSnapshot (WalkEvents.ArmFull.Functions.CreateAccDescTTEUpdate acc)
      (S1WF.ArmFull.Functions.CreateAccDescTTEUpdate acc)

theorem wxE_createS1TTW {ε α : Type} (tl : Bool) (vr : VARange) (acc : AccessDescriptor)
    (k : AccessDescriptor → SailME ε α)
    (hk : ∀ a, a.acctype = .AccessType_TTW → ScopedWalkQuietXE WalkOff (k a)) :
    ScopedWalkQuietXE WalkOff
      ((liftM (CreateAccDescS1TTW tl vr acc) : SailME ε AccessDescriptor) >>= k) := by
  refine wxE_bindWhen (reachable := fun a => a.acctype = .AccessType_TTW) ?_ ?_ hk
  · intro s t a _ h
    simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, ExceptT.run,
      Functor.map, EStateM.map] at h
    cases o : CreateAccDescS1TTW tl vr acc s with
    | error e u => rw [o] at h; cases h
    | ok a0 u =>
      have hta := createAccDescS1TTW_acctype tl vr acc s a0 u o
      rw [o] at h
      cases h
      exact hta
  · exact wxE_liftSnapshot (WalkEvents.ArmFull.Functions.CreateAccDescS1TTW tl vr acc)
      (S1WF.ArmFull.Functions.CreateAccDescS1TTW tl vr acc)

theorem wxE_fetch {ε : Type} (ee : BitVec 1) (wa : AddressDescriptor)
    (acc : AccessDescriptor) (fault : FaultRecord) (n : Nat) (ti : TranslationInfo)
    (httw : acc.acctype = .AccessType_TTW) :
    ScopedWalkQuietXE (ε := ε) WalkOff (liftM (FetchDescriptor ee wa acc fault n ti)) :=
  wxE_lift (fetchDescriptor_ttw_walkQuietX ee wa acc fault n ti httw)
    (keepsWalkFetch ee wa acc fault n ti)

theorem wxE_swap {ε : Type} {n : Nat} (f : FaultRecord) (old new : BitVec n)
    (ee : BitVec 1) (acc : AccessDescriptor) (ad : AddressDescriptor) (ti : TranslationInfo)
    (httw : acc.acctype = .AccessType_TTW) :
    ScopedWalkQuietXE (ε := ε) WalkOff (liftM (AArch64_MemSwapTableDesc f old new ee acc ad ti)) :=
  wxE_lift (memSwap_ttw_walkQuietX f old new ee acc ad ti httw)
    (keepsWalkSwap f old new ee acc ad ti)

theorem wxE_returnedFault {n : Nat} {α : Type} (fault : FaultRecord) (fallback : α) :
    ScopedWalkQuietXE WalkOff (do
      let address ← liftM (__UNKNOWN_AddressDescriptor ())
      let walk ← liftM (__UNKNOWN_TTWState ())
      let bits ← Sail.BitVec.castWidth <$> liftM (__UNKNOWN_bits n)
      ArmFull.SailME.throw (fault, address, walk, bits)
      pure fallback :
        SailME (FaultRecord × AddressDescriptor × TTWState × BitVec n) α) := by
  refine wxE_bind (wxE_liftSnapshot (by ev_known_i IsaWitness.Std.Leak.WalkEvents) (by
      ev_known_i S1WF)) fun _ => ?_
  refine wxE_bind (wxE_liftSnapshot (by ev_known_i IsaWitness.Std.Leak.WalkEvents) (by
      ev_known_i S1WF)) fun _ => ?_
  refine wxE_bind (wxE_map _ (wxE_liftSnapshot (by ev_known_i IsaWitness.Std.Leak.WalkEvents)
      (by ev_known_i S1WF))) fun _ => ?_
  exact wxE_bind (wxE_early _) (fun _ => wxE_pure _)

theorem wxE_faultValue (n : Nat) (fault : FaultRecord) :
    ScopedWalkQuietXE WalkOff (do
      let address ← liftM (__UNKNOWN_AddressDescriptor ())
      let walk ← liftM (__UNKNOWN_TTWState ())
      let bits ← Sail.BitVec.castWidth <$> liftM (__UNKNOWN_bits n)
      pure (fault, address, walk, bits) :
        SailME (FaultRecord × AddressDescriptor × TTWState × BitVec n)
          (FaultRecord × AddressDescriptor × TTWState × BitVec n)) := by
  refine wxE_bind (wxE_liftSnapshot (by ev_known_i IsaWitness.Std.Leak.WalkEvents) (by
      ev_known_i S1WF)) fun _ => ?_
  refine wxE_bind (wxE_liftSnapshot (by ev_known_i IsaWitness.Std.Leak.WalkEvents) (by
      ev_known_i S1WF)) fun _ => ?_
  refine wxE_bind (wxE_map _ (wxE_liftSnapshot (by ev_known_i IsaWitness.Std.Leak.WalkEvents)
      (by ev_known_i S1WF))) fun _ => ?_
  exact wxE_pure _

theorem s1RetryCond_wnx (n : Nat) (state : S1Retry n) :
    ScopedWalkQuietXE WalkOff (s1_loop0_condition n state) := by
  rcases state with ⟨aligned, address, old, descType, fault, new, aarch64, s2Fault, skl, walk⟩
  exact wxE_pure (new == old)

theorem s1TableCond_wnx (n : Nat) (state : S1Table n) :
    ScopedWalkQuietXE WalkOff (s1_loop1_condition n state) := by
  rcases state with ⟨aligned, address, desc, descType, fault, aarch64, s2mro, skl, addrDesc, walk⟩
  exact wxE_pure (descType == DescriptorType.DescriptorType_Leaf)

theorem s1RetryStep_wnx (params : S1TTWParams) (va : BitVec 64) (acc : AccessDescriptor)
    (n : Nat) (table : FullAddress) (address : AddressDescriptor) (root : TTWState) (aligned : Bool)
    (values : S1Retry n) :
    ScopedWalkQuietXE WalkOff (s1_loop0_body params va .Regime_EL20 acc n table address root
        aligned values) := by
  rcases values with ⟨a, oldAddress, desc, oldType, fault, newDesc, aarch64, s2fault, skl, state⟩
  unfold s1_loop0_body
  simp only []
  refine wxE_bind (wxE_liftSnapshot
    (WalkEvents.ArmFull.Functions.AArch64_DecodeDescriptorType n _ _ _ _ _)
    (S1WF.ArmFull.Functions.AArch64_DecodeDescriptorType n _ _ _ _ _)) fun kind => ?_
  refine wxE_bind ?_ (fun data => ?_)
  · cases kind
    case DescriptorType_Table =>
      simp only []
      refine wxE_bind (wxE_liftSnapshot
        (WalkEvents.ArmFull.Functions.AArch64_S1NextWalkStateTable n _ _ _ _ _)
        (S1WF.ArmFull.Functions.AArch64_S1NextWalkStateTable n _ _ _ _ _)) fun nextTable => ?_
      refine wxE_bind ?_ fun nextSkip => ?_
      · apply wxE_ite
        · intro _; exact wxE_bind (wxE_assert _ _) (fun _ => wxE_pure _)
        · exact fun _ => wxE_pure _
      refine wxE_bind (wxE_liftSnapshot (by ev_known_i IsaWitness.Std.Leak.WalkEvents) (by
          ev_known_i S1WF)) fun nextEntry => ?_
      refine wxE_bind (wxE_liftSnapshot (by ev_known_i IsaWitness.Std.Leak.WalkEvents) (by
          ev_known_i S1WF)) fun outOfRange => ?_
      refine wxE_bind ?_ (fun _ => wxE_pure _)
      apply wxE_ite
      · exact fun _ => wxE_returnedFault _ _
      · intro _
        refine wxE_bind ?_ fun updated => ?_
        · apply wxE_ite
          · intro _; exact wxE_bind (wxE_assert _ _) (fun _ => wxE_pure _)
          · exact fun _ => wxE_pure _
        refine wxE_bind ?_ fun blocked => ?_
        · apply wxE_ite
          · exact fun _ => wxE_liftSnapshot (by ev_known_i IsaWitness.Std.Leak.WalkEvents) (by
              ev_known_i S1WF)
          · exact fun _ => wxE_pure _
        refine wxE_bind ?_ (fun _ => wxE_pure _)
        apply wxE_ite
        · exact fun _ => wxE_returnedFault _ _
        · exact fun _ => wxE_pure _
    case DescriptorType_Leaf =>
      simp only []
      exact wxE_bind (wxE_liftSnapshot
        (WalkEvents.ArmFull.Functions.AArch64_S1NextWalkStateLeaf n _ _ _ _ _ _)
        (S1WF.ArmFull.Functions.AArch64_S1NextWalkStateLeaf n _ _ _ _ _ _)) (fun _ => wxE_pure _)
    case DescriptorType_Invalid =>
      simp only []
      exact wxE_returnedFault _ _
  · rcases data with ⟨nextAddress, nextFault, nextDesc, nextSkl, nextState⟩
    simp only [show (Regime.Regime_EL20 == Regime.Regime_EL10) = false from rfl,
      Bool.false_eq_true, ite_false, pure_bind]
    refine wxE_bind ?_ (fun _ => wxE_pure _)
    apply wxE_ite
    · intro _
      refine wxE_bind ?_ fun _ => ?_
      · refine wxE_bind (wxE_occ _) fun label => ?_
        exact wxE_liftSnapshot (by ev_known_i IsaWitness.Std.Leak.WalkEvents) (by ev_known_i S1WF)
      refine wxE_createTTEUpdate _ _ fun access httw => ?_
      refine wxE_bind (wxE_assert _ _) fun _ => ?_
      refine wxE_bind (wxE_swap _ _ _ _ access _ _ httw) fun result => ?_
      apply wxE_ite
      · intro _; exact wxE_bind (wxE_returnedFault _ ()) (fun _ => wxE_pure _)
      · exact fun _ => wxE_pure _
    · exact fun _ => wxE_pure _

theorem s1TableStep_wnx (params : S1TTWParams) (va : BitVec 64) (acc : AccessDescriptor)
    (n : Nat) (root : TTWState) (values : S1Table n) :
    ScopedWalkQuietXE WalkOff (s1_loop1_body params va .Regime_EL20 acc n root values) := by
  rcases values with ⟨aligned, addr, desc, kind, fault, aarch64, s2mro, skl, walkAddress, walk⟩
  unfold s1_loop1_body
  simp only [show (Regime.Regime_EL20 == Regime.Regime_EL10) = false from rfl,
    Bool.false_eq_true, ite_false, pure_bind]
  refine wxE_createS1TTW _ _ _ _ fun access httw => ?_
  refine wxE_bind ?_ fun s2fault => ?_
  · refine wxE_bind (wxE_occ 1603) fun label => ?_
    exact wxE_liftSnapshot (by ev_known_i IsaWitness.Std.Leak.WalkEvents) (by ev_known_i S1WF)
  refine wxE_bind ?_ fun _ => ?_
  · refine wxE_bind (wxE_occ 1604) fun label => ?_
    exact wxE_liftSnapshot (by ev_known_i IsaWitness.Std.Leak.WalkEvents) (by ev_known_i S1WF)
  refine wxE_bind ?_ fun fetched => ?_
  · refine wxE_bind (wxE_assert _ _) fun _ => ?_
    exact wxE_bind (wxE_map _ (wxE_fetch _ _ access _ _ _ httw)) fun _ => wxE_pure _
  rcases fetched with ⟨nextAligned, descriptor, nextFault, nextAarch64, nextS2Fault, nextMro⟩
  simp only []
  refine wxE_bind ?_ (fun _ => wxE_pure _)
  apply wxE_ite
  · exact fun _ => wxE_returnedFault _ _
  · intro _
    refine wxE_bind ?_ fun newDescriptor => ?_
    · refine wxE_bind (wxE_occ 1605) fun label => ?_
      exact wxE_map _ (wxE_unknownVec label _)
    refine wxE_bind ?_ (fun _ => wxE_pure _)
    exact wxE_until 1048576 (s1_loop0_condition n) _ (s1RetryCond_wnx n)
      (s1RetryStep_wnx params va acc n addr walkAddress walk nextMro) _

theorem s1Walk_wnx (f : FaultRecord) (params : S1TTWParams) (va : BitVec 64)
    (acc : AccessDescriptor) (n : Nat) :
    ScopedWalkQuietX WalkOff (AArch64_S1Walk f params va .Regime_EL20 acc n) := by
  rw [show AArch64_S1Walk f params va .Regime_EL20 acc n = _ from
    funext (s1_source f params va .Regime_EL20 acc n)]
  apply wxE_run
  refine wxE_bind (wxE_unknownBoolSite 1591) fun aarch64 => ?_
  refine wxE_bind (wxE_unknownBoolSite 1592) fun aligned => ?_
  refine wxE_bind ?_ fun tlbContext => ?_
  · refine wxE_bind (wxE_occ 1593) fun label => ?_
    exact wxE_liftSnapshot (by ev_known_i IsaWitness.Std.Leak.WalkEvents) (by ev_known_i S1WF)
  refine wxE_bind ?_ fun tlbRecord => ?_
  · refine wxE_bind (wxE_occ 1594) fun label => ?_
    exact wxE_liftSnapshot (by ev_known_i IsaWitness.Std.Leak.WalkEvents) (by ev_known_i S1WF)
  apply wxE_falseTlb
  simp only [Bool.false_eq_true, ite_false, pure_bind,
    show (Regime.Regime_EL20 == Regime.Regime_EL10) = false from rfl]
  refine wxE_bind ?_ fun epd => ?_
  · apply wxE_ite
    · intro _
      exact wxE_bind (wxE_liftSnapshot (by ev_known_i IsaWitness.Std.Leak.WalkEvents) (by
          ev_known_i S1WF)) (fun _ => wxE_pure _)
    · exact fun _ => wxE_pure _
  apply wxE_ite
  · exact fun _ => wxE_faultValue _ _
  · intro _
    refine wxE_bind (wxE_liftSnapshot (by ev_known_i IsaWitness.Std.Leak.WalkEvents) (by
        ev_known_i S1WF)) fun initial => ?_
    refine wxE_bind ?_ fun descriptor => ?_
    · refine wxE_bind (wxE_occ 1595) fun label => ?_
      exact wxE_map _ (wxE_unknownVec label _)
    refine wxE_bind ?_ fun initialAddress => ?_
    · refine wxE_bind (wxE_occ 1596) fun label => ?_
      exact wxE_liftSnapshot (by ev_known_i IsaWitness.Std.Leak.WalkEvents) (by ev_known_i S1WF)
    refine wxE_bind (wxE_liftSnapshot (by ev_known_i IsaWitness.Std.Leak.WalkEvents) (by
        ev_known_i S1WF)) fun mecid => ?_
    refine wxE_bind (wxE_liftSnapshot (by ev_known_i IsaWitness.Std.Leak.WalkEvents) (by
        ev_known_i S1WF)) fun enabled => ?_
    refine wxE_bind ?_ fun address => ?_
    · apply wxE_ite
      · intro _
        exact wxE_bind (wxE_liftSnapshot (by ev_known_i IsaWitness.Std.Leak.WalkEvents) (by
            ev_known_i S1WF)) (fun _ => wxE_pure _)
      · exact fun _ => wxE_pure _
    refine wxE_bind ?_ fun kind => ?_
    · refine wxE_bind (wxE_occ 1597) fun label => ?_
      exact wxE_liftSnapshot (by ev_known_i IsaWitness.Std.Leak.WalkEvents) (by ev_known_i S1WF)
    refine wxE_bind (wxE_liftSnapshot (by ev_known_i IsaWitness.Std.Leak.WalkEvents) (by
        ev_known_i S1WF)) fun entry => ?_
    refine wxE_bind (wxE_liftSnapshot (by ev_known_i IsaWitness.Std.Leak.WalkEvents) (by
        ev_known_i S1WF)) fun badAddress => ?_
    apply wxE_ite
    · exact fun _ => wxE_faultValue _ _
    · intro _
      refine wxE_bind
        (wxE_until 1048576 (s1_loop1_condition n) _ (s1TableCond_wnx n)
          (s1TableStep_wnx params va acc n initial) _) fun final => ?_
      rcases final with ⟨_, _, descriptor, descType, fault, _, _, _, walkAddress, walk⟩
      simp only []
      refine wxE_bind (wxE_liftSnapshot (by ev_known_i IsaWitness.Std.Leak.WalkEvents) (by
          ev_known_i S1WF)) fun oa => ?_
      refine wxE_bind ?_ fun contiguousFault => ?_
      · apply wxE_ite
        · exact fun _ => wxE_liftSnapshot (by ev_known_i IsaWitness.Std.Leak.WalkEvents) (by
            ev_known_i S1WF)
        · exact fun _ => wxE_pure _
      refine wxE_bind ?_ fun finalFault => ?_
      · apply wxE_ite
        · exact fun _ => wxE_pure _
        · intro _
          refine wxE_bind ?_ fun blocks => ?_
          · apply wxE_ite
            · exact fun _ => wxE_liftSnapshot (by ev_known_i IsaWitness.Std.Leak.WalkEvents) (by
                ev_known_i S1WF)
            · exact fun _ => wxE_pure _
          apply wxE_ite
          · exact fun _ => wxE_pure _
          · intro _
            refine wxE_bind (wxE_assert _ _) fun _ => ?_
            refine wxE_bind (wxE_liftSnapshot (by ev_known_i IsaWitness.Std.Leak.WalkEvents)
                (by ev_known_i S1WF)) fun amec => ?_
            apply wxE_ite
            · exact fun _ => wxE_pure _
            · intro _
              refine wxE_bind (wxE_liftSnapshot (by ev_known_i IsaWitness.Std.Leak.WalkEvents)
                  (by ev_known_i S1WF)) fun badOutput => ?_
              apply wxE_ite
              · exact fun _ => wxE_pure _
              · intro _
                refine wxE_bind ?_ (fun _ => wxE_pure _)
                apply wxE_ite
                · intro _
                  refine wxE_bind ?_ (fun _ => wxE_pure _)
                  apply wxE_ite
                  · intro _
                    exact wxE_bind (wxE_liftSnapshot
                        (WalkEvents.ArmFull.Functions.__IMPDEF_boolean _) (by ev_known_i S1WF))
                      (fun _ => wxE_pure _)
                  · exact fun _ => wxE_pure _
                · exact fun _ => wxE_pure _
      apply wxE_ite
      · exact fun _ => wxE_faultValue _ _
      · intro _
        rw [bind_assoc]
        apply wxE_falseTlb
        simp only [Bool.false_and, Bool.false_eq_true, ite_false, pure_bind]
        exact wxE_pure _

end
