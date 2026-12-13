/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleExplicitV2
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleMemCalls
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleMemCalls
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.RmwFrame
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Core.Tools.Pilot.DemandedProjection
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.ExceptLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.FiniteControl
public import IsaWitness.ModelIface.Core.Tools.Pilot.InvariantLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.Log
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopFrame
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEventsBase
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEventsBase
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.checkDebug_events
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.speStart_events
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.speStop_events
public import
    IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.s1CheckPermissions_events
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.createAccDescGPR_events
public import
    IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.createAccDescExLDST_events
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.writeGic_events
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.gicAck_events
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.CreateAccDescTTEUpdate
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_BlocknTFaults
public import
    IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_ContiguousBitFaults
public import
    IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_DecodeDescriptorType
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_OAOutOfRange
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_S1AMECFault
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_S1DCacheEnabled
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_S1EPD
public import
    IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_S1InitialTTWState
public import
    IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_S1NextWalkStateLeaf
public import
    IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_S1NextWalkStateTable
public import
    IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_S1SLTTEntryAddress
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_TTEntryAddress
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_TTWalkMECID
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.ContiguousSize
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.CreateAccDescS1TTW
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.EL2Enabled
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.__IMPDEF_boolean
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.NormalNCMemAttr
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.StageOA
public import
    IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.__UNKNOWN_AddressDescriptor
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.__UNKNOWN_TTWState
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.__UNKNOWN_bits
public import
    IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.undefined_AddressDescriptor
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.undefined_DescriptorType
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.undefined_FaultRecord
public import
    IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.undefined_PhysMemRetStatus
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.undefined_TLBContext
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.undefined_TLBRecord
public import
    IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_GenerateDebugExceptions
public import
    IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_GenerateDebugExceptionsFrom
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_GetS1TTWParams
public import
    IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_GetTranslationStartInfo
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_MaxTxSZ
public import
    IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_S1CheckPermissions
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_S1DisabledOutput
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_S1Enabled
public import
    IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_S1HasAlignmentFault
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_S1ICacheEnabled
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_S1MinTxSZ
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_S1OutputMECID
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_S1TxSZFaults
public import
    IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_SettingAccessFlagPermitted
public import
    IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.AArch64_SettingDirtyStatePermitted
public import
    IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.ConstrainUnpredictableBool
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.CreateAddressDescriptor
public import
    IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.CreateFaultyAddressDescriptor
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.CurrentSecurityState
public import
    IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.HaltOnBreakpointOrWatchpoint
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.HaltingAllowed
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.HaveMTE2Ext
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.HaveRME
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.HaveSVE
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.HaveTME
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.NoFault__1
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.S1TLBLookup
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.SetInGuardedPage
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.TranslationRegime
public import
    IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.undefined_AccessDescriptor
public import
    IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.undefined_MemoryAttributes
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.undefined_SecurityState
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.undefined_TLBLine
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.undefined_TTWState
public import IsaWitness.ModelIface.Step.Exception.Internal.Frames.CacheWalkFaultLoop
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Descriptor
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Descriptor
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Translate
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.S1Loops
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.S1Walk
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.S1Translate
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Translate
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-!
# `IsaWitness.Std.UserView.Leak.Internal.Leak.CycleWalkNoExplicit`: Non-explicit event discipline
    for page-table walks

Proves that page-table walk operations (`PhysMemRead` / `PhysMemWrite` with `AccessType_TTW`,
`gic_read_ram`, `__ReadGIC`, `__WriteGIC`, and the pure query/debug leaves of
`AArch64_TranslateAddress`) emit only `NonGicNonExplicit` events — so any walk whose read addresses
avoid GIC MMIO (`pa >>> 16 ≠ GIC_BASE.toNat`) emits zero `dataVATrace` entries and only
`isNonExplicitEvent`s.
-/

namespace IsaWitness.Std.Leak

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Core.ObservationFrame

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

/-! ## 1. `NonGicNonExplicit` and `WalkNoExplicit` monad predicate -/

/-- Either a GIC MMIO read (only possible via `__ReadGIC 0x1C04`) or a non-explicit event with
empty `dataVATrace`. -/
def NonGicNonExplicit (e : Event) : Prop :=
  (match e with | .memRead pa _ _ _ _ => pa >>> 16 = GIC_BASE.toNat | _ => False) ∨
  (isNonExplicitEvent e ∧ dataVATrace [e] = [] ∧ dataVATraceV2 [e] = [])

/-- A `SailM` action appends only `NonGicNonExplicit` events on `.ok`. -/
def WalkNoExplicit {α : Type} (m : SailM α) : Prop :=
  ∀ s a t, m s = .ok a t →
    EventsPrefix s t ∧ ∀ e ∈ eventDelta s t, NonGicNonExplicit e

/-- If a list of `NonGicNonExplicit` events contains no GIC MMIO reads, then every event is
non-explicit and its `dataVATrace` is `[]`. -/
theorem nonGicNonExplicit_to_dataVATraceV2_nil {L : List Event}
    (hL : ∀ e ∈ L, NonGicNonExplicit e)
    (hnoGic : ∀ e ∈ L, ∀ pa n va k v, e = .memRead pa n va k v → pa >>> 16 ≠ GIC_BASE.toNat) :
    (∀ e ∈ L, isNonExplicitEvent e) ∧ dataVATrace L = [] ∧ dataVATraceV2 L = [] := by
  induction L with
  | nil =>
    refine ⟨fun _ h => ?_, rfl, rfl⟩
    cases h
  | cons e es ih =>
    have he := hL e List.mem_cons_self
    have hg := hnoGic e List.mem_cons_self
    have hne : isNonExplicitEvent e ∧ dataVATrace [e] = [] ∧ dataVATraceV2 [e] = [] := by
      rcases he with hgic | hok
      · cases e with
        | memRead pa n va k v => exact False.elim (hg pa n va k v rfl hgic)
        | _ => cases hgic
      · exact hok
    have ⟨hes1, hes2, hes3⟩ := ih (fun e' hm => hL e' (List.mem_cons_of_mem _ hm))
      (fun e' hm => hnoGic e' (List.mem_cons_of_mem _ hm))
    refine ⟨fun e' hm => ?_, ?_, ?_⟩
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact hne.1
      · exact hes1 e' hm
    · have h1 : dataVATrace (e :: es) = dataVATrace ([e] ++ es) := rfl
      rw [h1, dataVATrace_append, hne.2.1, List.nil_append, hes2]
    · have h1 : dataVATraceV2 (e :: es) = dataVATraceV2 ([e] ++ es) := rfl
      rw [h1, dataVATraceV2_append, hne.2.2, List.nil_append, hes3]

theorem nonGicNonExplicit_to_dataVATrace_nil {L : List Event}
    (hL : ∀ e ∈ L, NonGicNonExplicit e)
    (hnoGic : ∀ e ∈ L, ∀ pa n va k v, e = .memRead pa n va k v → pa >>> 16 ≠ GIC_BASE.toNat) :
    (∀ e ∈ L, isNonExplicitEvent e) ∧ dataVATrace L = [] := by
  have h := nonGicNonExplicit_to_dataVATraceV2_nil hL hnoGic
  exact ⟨h.1, h.2.1⟩

theorem WalkNoExplicit.pure {α : Type} (a : α) : WalkNoExplicit (Pure.pure a : SailM α) := by
  intro s b t h
  simp only [Pure.pure, EStateM.pure, EStateM.Result.ok.injEq] at h
  rcases h with ⟨_, rfl⟩
  exact ⟨EventsPrefix.refl _, by simp [eventDelta]⟩

theorem WalkNoExplicit.bind {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : WalkNoExplicit m) (hk : ∀ a, WalkNoExplicit (k a)) :
    WalkNoExplicit (m >>= k) := by
  intro s b t h
  simp only [Bind.bind, EStateM.bind] at h
  cases o : m s with
  | error e u => rw [o] at h; cases h
  | ok a u =>
    rw [o] at h
    obtain ⟨hp1, hne1⟩ := hm s a u o
    obtain ⟨hp2, hne2⟩ := hk a u b t h
    refine ⟨hp1.trans hp2, ?_⟩
    intro e he
    rw [hp1.eventDelta_append hp2, List.mem_append] at he
    rcases he with he | he
    · exact hne1 e he
    · exact hne2 e he

theorem WalkNoExplicit.of_preserves_events {α : Type} {m : SailM α}
    (h : Preserves (fun s : State => s.events) m) : WalkNoExplicit m := by
  intro s a t hr
  have hev : t.events = s.events := by
    have := h s
    rw [hr] at this
    exact this
  refine ⟨EventsPrefix.of_append (δ := []) (by simp [hev]), ?_⟩
  simp [eventDelta, hev]

theorem WalkNoExplicit.logEvent (e : Event) (h : NonGicNonExplicit e) :
    WalkNoExplicit (PreSail.logEvent e : SailM Unit) := by
  intro s a t hr
  simp only [PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
    EStateM.Result.ok.injEq] at hr
  rcases hr with ⟨_, rfl⟩
  have ha : ({ s with events := s.events.push e } : State).events.toList = s.events.toList ++ [e] :=
      by
    simp [Array.toList_push]
  refine ⟨EventsPrefix.of_append ha, ?_⟩
  rw [eventDelta_of_append ha]
  intro e' he'
  simp only [List.mem_singleton] at he'
  subst he'
  exact h

/-! ## 2. Event-preservation frames for pure walk/debug leaves via `source_projection_frame` -/


/-! ## 3. `AccessType_TTW` `PhysMemRead` / `PhysMemWrite` (unconditional `WalkNoExplicit`) -/

theorem accessKind_ttw (acc : AccessDescriptor) (h : acc.acctype = .AccessType_TTW) :
    AccessDescriptor_to_Access_kind acc = .AK_ttw () := by
  unfold AccessDescriptor_to_Access_kind
  rw [h]

theorem gic_read_ram_walkNoExplicit (offset : BitVec 16) :
    WalkNoExplicit (gic_read_ram offset) := by
  intro s a t hr
  unfold gic_read_ram at hr
  simp only [Bind.bind, EStateM.bind] at hr
  cases o1 : CreateAccDescGPR MemOp.MemOp_LOAD false true false s with
  | error e u => rw [o1] at hr; cases hr
  | ok acc u1 =>
    rw [o1] at hr; dsimp only at hr
    have hev1 : u1.events = s.events := by
      have := createAccDescGPR_events MemOp.MemOp_LOAD false true false s
      rw [o1] at this; exact this
    let req := read_request acc none 4
      (Sail.BitVec.zeroExtend (Sail.BitVec.zeroExtend (GIC_BASE +++ offset) 56) 64)
      (Sail.BitVec.zeroExtend (GIC_BASE +++ offset) 56)
    cases o2 : ConcurrencyInterfaceV1.sail_mem_read req u1 with
    | error e u => rw [o2] at hr; cases hr
    | ok res u2 =>
      rw [o2] at hr; dsimp only at hr
      cases res with
      | Err f =>
        simp only [ArmFull.assert, PreSail.assert, Bool.false_eq_true, ↓reduceIte,
          EStateM.bind, throw] at hr
        cases hr
      | Ok bv =>
        simp only [Pure.pure, EStateM.pure, EStateM.Result.ok.injEq] at hr
        rcases hr with ⟨_, rfl⟩
        have heq := sail_mem_read_state_eq req u1 u2 (Result.Ok bv) o2
        have hpa : req.pa.toNat >>> 16 = GIC_BASE.toNat := by
          have h1 : req.pa.toNat = (GIC_BASE +++ offset).toNat := by
            simp only [req, read_request, Sail.BitVec.zeroExtend, BitVec.toNat_setWidth]
            exact Nat.mod_eq_of_lt (Nat.lt_trans (GIC_BASE +++ offset).isLt (by decide))
          rw [h1, BitVec.toNat_append, Nat.shiftRight_or_distrib, Nat.shiftLeft_shiftRight,
            Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt offset.isLt, Nat.or_zero]
        have ha : u2.events.toList = s.events.toList ++
            [Event.memRead req.pa.toNat 4 (req.va.map (·.toNat)) req.access_kind req.tag] := by
          rw [heq]; simp [hev1, Array.toList_push]
        refine ⟨EventsPrefix.of_append ha, ?_⟩
        rw [eventDelta_of_append ha]
        intro e he
        simp only [List.mem_singleton] at he
        subst he
        exact Or.inl hpa

theorem readGic_walkNoExplicit (offset : BitVec 16) :
    WalkNoExplicit (__ReadGIC offset) := by
  unfold __ReadGIC
  split
  · exact WalkNoExplicit.pure _
  · exact WalkNoExplicit.pure _
  · exact WalkNoExplicit.bind (gic_read_ram_walkNoExplicit 0x1C04#16) fun _ =>
      gic_read_ram_walkNoExplicit 0x1C04#16
  · exact WalkNoExplicit.of_preserves_events (fun _ => rfl)
  · exact WalkNoExplicit.bind (WalkNoExplicit.of_preserves_events (gicAck_events ())) fun _ =>
      WalkNoExplicit.pure _
  · exact WalkNoExplicit.pure _
  · exact WalkNoExplicit.pure _

theorem physMemRead_ttw_walkNoExplicit (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (ti : Option TranslationInfo) (httw : acc.acctype = .AccessType_TTW) :
    WalkNoExplicit (PhysMemRead ad n acc ti) := by
  unfold PhysMemRead
  dsimp only
  split
  · exact WalkNoExplicit.bind (readGic_walkNoExplicit _) fun _ => WalkNoExplicit.pure _
  · split
    · exact WalkNoExplicit.pure _
    · refine WalkNoExplicit.bind (m := PreSail.sail_mem_read
                                  (read_request acc ti n ad.vaddress ad.paddress.address)) ?_
                                  (fun _ => WalkNoExplicit.pure _)
      intro s res u o
      let req := read_request acc ti n ad.vaddress ad.paddress.address
      have heq := sail_mem_read_state_eq req s u res o
      have hak : req.access_kind = .AK_ttw () := accessKind_ttw acc httw
      have ha : u.events.toList = s.events.toList ++
          [Event.memRead req.pa.toNat n (req.va.map (·.toNat)) (.AK_ttw ()) req.tag] := by
        rw [heq, hak]; simp [Array.toList_push]
      refine ⟨EventsPrefix.of_append ha, ?_⟩
      rw [eventDelta_of_append ha]
      intro e he
      simp only [List.mem_singleton] at he
      subst he
      exact Or.inr ⟨rfl, rfl, rfl⟩


theorem physMemWrite_ttw_walkNoExplicit (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (ti : Option TranslationInfo) (v : BitVec (8 * n)) (httw : acc.acctype = .AccessType_TTW) :
    WalkNoExplicit (PhysMemWrite ad n acc ti v) := by
  unfold PhysMemWrite
  dsimp only
  split
  · exact WalkNoExplicit.bind (WalkNoExplicit.of_preserves_events (writeGic_events _ _)) fun _ =>
      WalkNoExplicit.pure _
  · split
    · exact WalkNoExplicit.pure _
    · refine WalkNoExplicit.bind (m := PreSail.sail_mem_write
                                  (write_request acc ti n ad.vaddress ad.paddress.address
                                   (Sail.BitVec.castWidth v))) ?_ (fun _ => WalkNoExplicit.pure _)
      intro s res u o
      let req := write_request acc ti n ad.vaddress ad.paddress.address (Sail.BitVec.castWidth v)
      have hrun := Mem.Store.sailMemWrite_run req (Sail.BitVec.castWidth v) rfl s
      rw [o] at hrun
      simp only [EStateM.Result.ok.injEq] at hrun
      rcases hrun with ⟨_, hu⟩
      have hak : req.access_kind = .AK_ttw () := accessKind_ttw acc httw
      have ha : u.events.toList =
          s.events.toList ++
            [Event.memWrite req.pa.toNat n (Option.map (fun x => x.toNat) req.va) (.AK_ttw ()) req.value req.tag] :=
              by
        rw [hu, hak]; simp [Array.toList_push]
      refine ⟨EventsPrefix.of_append ha, ?_⟩
      rw [eventDelta_of_append ha]
      intro e he
      simp only [List.mem_singleton] at he
      subst he
      exact Or.inr ⟨trivial, rfl, rfl⟩


/-! ## Auxiliary fields preservation (`tags`, `cycleCount`, `sailOutput`) -/

def auxObs (s : State) : Unit × Nat × Array String :=
  (s.tags, s.cycleCount, s.sailOutput)

theorem occLabel_aux (site : Nat) :
    Preserves auxObs (PreSail.occLabel site : SailM ChoiceLabel) :=
  fun _ => rfl

/-! ## Scoped `WalkNoExplicit` combinators -/

def ScopedWalkNoExplicit {α : Type} (scope : State → Prop) (m : SailM α) : Prop :=
  ∀ s res u, scope s → m s = .ok res u →
    EventsPrefix s u ∧ ∀ e ∈ eventDelta s u, NonGicNonExplicit e

theorem ScopedWalkNoExplicit.of_walk {α : Type} {scope : State → Prop} {m : SailM α}
    (h : WalkNoExplicit m) : ScopedWalkNoExplicit scope m :=
  fun s res u _ hm => h s res u hm

theorem ScopedWalkNoExplicit.of_preserves_events {α : Type} {scope : State → Prop} {m : SailM α}
    (h : Preserves eventsObs m) : ScopedWalkNoExplicit scope m :=
  ScopedWalkNoExplicit.of_walk (WalkNoExplicit.of_preserves_events h)

theorem ScopedWalkNoExplicit.pure {α : Type} {scope : State → Prop} (a : α) :
    ScopedWalkNoExplicit scope (Pure.pure a : SailM α) :=
  ScopedWalkNoExplicit.of_walk (WalkNoExplicit.pure a)

theorem ScopedWalkNoExplicit.bind {α β : Type} {scope : State → Prop} {m : SailM α}
    {k : α → SailM β}
    (hm : ScopedWalkNoExplicit scope m) (hkeep : ∀ {s t a}, scope s → m s = .ok a t → scope t)
    (hk : ∀ a, ScopedWalkNoExplicit scope (k a)) :
    ScopedWalkNoExplicit scope (m >>= k) := by
  intro s res u hs hrun
  simp only [Bind.bind, EStateM.bind] at hrun
  cases h1 : m s with
  | error e s1 => rw [h1] at hrun; cases hrun
  | ok a s1 =>
    rw [h1] at hrun
    have ⟨hp1, he1⟩ := hm s a s1 hs h1
    have hs1 : scope s1 := hkeep hs h1
    have ⟨hp2, he2⟩ := hk a s1 res u hs1 hrun
    refine ⟨hp1.trans hp2, ?_⟩
    rw [hp1.eventDelta_append hp2]
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact he1 e h
    · exact he2 e h

theorem ScopedWalkNoExplicit.bindWhen {α β : Type} {scope : State → Prop} {m : SailM α}
    {k : α → SailM β}
    {reachable : α → Prop}
    (hproj : ∀ {s t : State} {a : α}, scope s → m s = .ok a t → reachable a ∧ scope t)
    (hm : ScopedWalkNoExplicit scope m)
    (hk : ∀ a, reachable a → ScopedWalkNoExplicit scope (k a)) :
    ScopedWalkNoExplicit scope (m >>= k) := by
  intro s res u hs hrun
  simp only [Bind.bind, EStateM.bind] at hrun
  cases h1 : m s with
  | error e s1 => rw [h1] at hrun; cases hrun
  | ok a s1 =>
    rw [h1] at hrun
    have ⟨hp1, he1⟩ := hm s a s1 hs h1
    have ⟨hr, hs1⟩ := hproj hs h1
    have ⟨hp2, he2⟩ := hk a hr s1 res u hs1 hrun
    refine ⟨hp1.trans hp2, ?_⟩
    rw [hp1.eventDelta_append hp2]
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact he1 e h
    · exact he2 e h

theorem ScopedWalkNoExplicit.congr {α : Type} {scope : State → Prop} {m n : SailM α}
    (heq : ∀ s, scope s → m s = n s) (hn : ScopedWalkNoExplicit scope n) :
    ScopedWalkNoExplicit scope m := by
  intro s res u hs hm
  rw [heq s hs] at hm
  exact hn s res u hs hm

theorem ScopedWalkNoExplicit.mono {α : Type} {s1 s2 : State → Prop} {m : SailM α}
    (himp : ∀ s, s1 s → s2 s) (hm : ScopedWalkNoExplicit s2 m) :
    ScopedWalkNoExplicit s1 m :=
  fun s res u hs hrun => hm s res u (himp s hs) hrun

theorem ScopedWalkNoExplicit.ite {α : Type} {scope : State → Prop} (c : Prop) [Decidable c]
    {a b : SailM α} (ha : c → ScopedWalkNoExplicit scope a)
        (hb : ¬ c → ScopedWalkNoExplicit scope b) :
    ScopedWalkNoExplicit scope (if c then a else b) := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

theorem ScopedWalkNoExplicit.occLabel {scope : State → Prop} (site : Nat) :
    ScopedWalkNoExplicit scope (PreSail.occLabel site : SailM ChoiceLabel) :=
  ScopedWalkNoExplicit.of_preserves_events (occLabel_events site)

theorem ScopedWalkNoExplicit.assert {scope : State → Prop} (test : Bool) (msg : String) :
    ScopedWalkNoExplicit scope (ArmFull.assert test msg : SailM Unit) := by
  cases test
  · intro s res u _ h; cases h
  · exact ScopedWalkNoExplicit.pure ()

open IsaWitness.Std.UserView.Decode.CacheWalk in
theorem fetchDescriptor_ttw_walkNoExplicit (ee : BitVec 1) (wa : AddressDescriptor)
    (acc : AccessDescriptor) (fault : FaultRecord) (n : Nat) (ti : TranslationInfo)
    (httw : acc.acctype = .AccessType_TTW) :
    ScopedWalkNoExplicit WalkOff (FetchDescriptor ee wa acc fault n ti) := by
  refine ScopedWalkNoExplicit.congr (fetchOff_run ee wa acc fault n ti) ?_
  unfold fetchOff
  refine ScopedWalkNoExplicit.bind (ScopedWalkNoExplicit.assert _ _) (keepsAssert _ _) fun _ => ?_
  refine ScopedWalkNoExplicit.bind (ScopedWalkNoExplicit.occLabel _) (keepsOcc _) fun _ => ?_
  refine ScopedWalkNoExplicit.bind (ScopedWalkNoExplicit.occLabel _) (keepsOcc _) fun _ => ?_
  refine ScopedWalkNoExplicit.bind
    (ScopedWalkNoExplicit.of_walk (physMemRead_ttw_walkNoExplicit _ _ _ _ httw))
    (keepsRead _ _ _ _) fun _ => ?_
  exact ScopedWalkNoExplicit.pure _

open IsaWitness.Std.UserView.Decode.CacheWalk in
theorem memSwap_ttw_walkNoExplicit {n : Nat} (f : FaultRecord) (old new : BitVec n)
    (ee : BitVec 1) (acc : AccessDescriptor) (ad : AddressDescriptor) (ti : TranslationInfo)
    (httw : acc.acctype = .AccessType_TTW) :
    ScopedWalkNoExplicit WalkOff (AArch64_MemSwapTableDesc f old new ee acc ad ti) := by
  refine ScopedWalkNoExplicit.congr (swapOff_run f old new ee acc ad ti) ?_
  unfold swapOff
  refine ScopedWalkNoExplicit.bind (ScopedWalkNoExplicit.occLabel _) (keepsOcc _) fun _ => ?_
  refine ScopedWalkNoExplicit.bind (ScopedWalkNoExplicit.occLabel _) (keepsOcc _) fun _ => ?_
  refine ScopedWalkNoExplicit.bind (ScopedWalkNoExplicit.occLabel _) (keepsOcc _) fun _ => ?_
  refine ScopedWalkNoExplicit.bind (ScopedWalkNoExplicit.occLabel _) (keepsOcc _) fun _ => ?_
  refine ScopedWalkNoExplicit.bind
    (ScopedWalkNoExplicit.of_walk (physMemRead_ttw_walkNoExplicit _ _ _ _ httw))
    (keepsRead _ _ _ _) fun _ => ?_
  apply ScopedWalkNoExplicit.ite
  · intro _
    refine ScopedWalkNoExplicit.bind
      (ScopedWalkNoExplicit.of_walk (physMemWrite_ttw_walkNoExplicit _ _ _ _ _ httw))
      (keepsWrite _ _ _ _ _) fun _ => ?_
    exact ScopedWalkNoExplicit.pure _
  · intro _
    exact ScopedWalkNoExplicit.pure _


/-! ## `AccessType_TTW` preservation for `NewAccDesc`, `CreateAccDescS1TTW`,
    `CreateAccDescTTEUpdate` -/

theorem bind_ok {α β : Type} {m : SailM α} {k : α → SailM β} {s t : State} {b : β}
    (h : (m >>= k) s = .ok b t) : ∃ a u, m s = .ok a u ∧ k a u = .ok b t := by
  simp only [Bind.bind, EStateM.bind] at h
  cases o : m s with
  | error e u => rw [o] at h; cases h
  | ok a u => rw [o] at h; exact ⟨a, u, rfl, h⟩

theorem newAccDesc_acctype (acctype : AccessType) (s : State) (acc : AccessDescriptor) (u : State)
    (h : NewAccDesc acctype s = .ok acc u) : acc.acctype = acctype := by
  unfold NewAccDesc at h
  obtain ⟨ad1, s1, _, h⟩ := bind_ok h
  obtain ⟨w0, s2, _, h⟩ := bind_ok h
  obtain ⟨w1, s3, _, h⟩ := bind_ok h
  obtain ⟨w2, s4, _, h⟩ := bind_ok h
  obtain ⟨w3, s5, _, h⟩ := bind_ok h
  simp only [Pure.pure, EStateM.pure, EStateM.Result.ok.injEq] at h
  rcases h with ⟨rfl, _⟩
  rfl

theorem createAccDescS1TTW_acctype (tl : Bool) (vr : VARange) (accIn : AccessDescriptor)
    (s : State) (acc : AccessDescriptor) (u : State)
    (h : CreateAccDescS1TTW tl vr accIn s = .ok acc u) : acc.acctype = .AccessType_TTW := by
  unfold CreateAccDescS1TTW at h
  obtain ⟨ad1, s1, h1, h⟩ := bind_ok h
  have ha := newAccDesc_acctype .AccessType_TTW s ad1 s1 h1
  simp only [Pure.pure, EStateM.pure, EStateM.Result.ok.injEq] at h
  rcases h with ⟨rfl, _⟩
  exact ha

theorem createAccDescTTEUpdate_acctype (accIn : AccessDescriptor)
    (s : State) (acc : AccessDescriptor) (u : State)
    (h : CreateAccDescTTEUpdate accIn s = .ok acc u) : acc.acctype = .AccessType_TTW := by
  unfold CreateAccDescTTEUpdate at h
  obtain ⟨ad1, s1, h1, h⟩ := bind_ok h
  have ha := newAccDesc_acctype .AccessType_TTW s ad1 s1 h1
  simp only [Pure.pure, EStateM.pure, EStateM.Result.ok.injEq] at h
  rcases h with ⟨rfl, _⟩
  exact ha

/-! ## Event-preservation frames for all pure `AArch64_TranslateAddress` / `AArch64_S1Walk` leaves
    -/

/-! ## `SailME` (`ScopedWalkNoExplicitE`) combinators -/

def ScopedWalkNoExplicitE {ε α : Type} (scope : State → Prop) (m : SailME ε α) : Prop :=
  ScopedWalkNoExplicit scope (ExceptT.run m) ∧
  (∀ {s t : State} {r : Except (Sail.Error exception ⊕ ε) α}, scope s → ExceptT.run m s = .ok r t → scope t)

theorem wneE_run {α : Type} {scope : State → Prop} {m : SailME α α}
    (h : ScopedWalkNoExplicitE scope m) : ScopedWalkNoExplicit scope (ArmFull.SailME.run m) := by
  intro s res u hs hrun
  simp only [ArmFull.SailME.run, PreSail.PreSailME.run, Bind.bind, EStateM.bind] at hrun
  cases ho : ExceptT.run m s with
  | error e u0 => rw [ho] at hrun; cases hrun
  | ok r u0 =>
    rw [ho] at hrun; dsimp only at hrun
    cases r with
    | error e =>
      cases e with
      | inl ex =>
        simp only [MonadExcept.throw] at hrun
        cases hrun
      | inr a =>
        simp only [Pure.pure, EStateM.pure, EStateM.Result.ok.injEq] at hrun
        rcases hrun with ⟨_, rfl⟩
        exact h.1 s (.error (.inr a)) u0 hs ho
    | ok a =>
      simp only [Pure.pure, EStateM.pure, EStateM.Result.ok.injEq] at hrun
      rcases hrun with ⟨_, rfl⟩
      exact h.1 s (.ok a) u0 hs ho

theorem wneE_pure {ε α : Type} {scope : State → Prop} (a : α) :
    ScopedWalkNoExplicitE (ε := ε) scope (Pure.pure a) :=
  ⟨ScopedWalkNoExplicit.pure (Except.ok a), fun hs h => by cases h; exact hs⟩

theorem wneE_early {ε α : Type} {scope : State → Prop} (e : ε) :
    ScopedWalkNoExplicitE (α := α) scope (ArmFull.SailME.throw e) :=
  ⟨ScopedWalkNoExplicit.pure (Except.error (Sum.inr e)), fun hs h => by cases h; exact hs⟩

theorem wneE_lift {ε α : Type} {scope : State → Prop} {m : SailM α}
    (hm : ScopedWalkNoExplicit scope m)
    (hkeep : ∀ {s t a}, scope s → m s = .ok a t → scope t) :
    ScopedWalkNoExplicitE (ε := ε) scope (liftM m) := by
  refine ⟨fun s res u hs h => ?_, fun {s t r} hs h => ?_⟩
  · simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, ExceptT.run,
      Functor.map, EStateM.map] at h
    cases o : m s with
    | error e u0 => rw [o] at h; cases h
    | ok a u0 => rw [o] at h; cases h; exact hm s a u hs o
  · simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, ExceptT.run,
      Functor.map, EStateM.map] at h
    cases o : m s with
    | error e u0 => rw [o] at h; cases h
    | ok a u0 => rw [o] at h; cases h; exact hkeep hs o

theorem wneE_bind {ε α β : Type} {scope : State → Prop} {m : SailME ε α} {k : α → SailME ε β}
    (hm : ScopedWalkNoExplicitE scope m) (hk : ∀ a, ScopedWalkNoExplicitE scope (k a)) :
    ScopedWalkNoExplicitE scope (m >>= k) := by
  have eq : ExceptT.run (m >>= k) =
      (ExceptT.run m >>= fun r : Except (Sail.Error exception ⊕ ε) α =>
        match r with
        | .error e => pure (.error e)
        | .ok a => ExceptT.run (k a)) := by
    simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk]
    congr 1; funext r; cases r <;> rfl
  refine ⟨fun s res u hs h => ?_, fun {s t r} hs h => ?_⟩
  · rw [eq] at h
    obtain ⟨r0, s1, o, h⟩ := bind_ok h
    cases r0 with
    | error e =>
      simp only [Pure.pure, EStateM.pure, EStateM.Result.ok.injEq] at h
      rcases h with ⟨_, rfl⟩
      exact hm.1 s (.error e) s1 hs o
    | ok a =>
      have ⟨hp1, he1⟩ := hm.1 s (.ok a) s1 hs o
      have hs1 := hm.2 hs o
      have ⟨hp2, he2⟩ := (hk a).1 s1 res u hs1 h
      refine ⟨hp1.trans hp2, ?_⟩
      rw [hp1.eventDelta_append hp2]
      intro ev hev
      rcases List.mem_append.mp hev with h1 | h2
      · exact he1 ev h1
      · exact he2 ev h2
  · rw [eq] at h
    obtain ⟨r0, s1, o, h⟩ := bind_ok h
    cases r0 with
    | error e =>
      simp only [Pure.pure, EStateM.pure, EStateM.Result.ok.injEq] at h
      rcases h with ⟨_, rfl⟩
      exact hm.2 hs o
    | ok a => exact (hk a).2 (hm.2 hs o) h

theorem wneE_bindWhen {ε α β : Type} {scope : State → Prop} {m : SailME ε α} {k : α → SailME ε β}
    {reachable : α → Prop}
    (hproj : ∀ {s t : State} {a : α}, scope s → ExceptT.run m s = .ok (Except.ok a) t → reachable a)
    (hm : ScopedWalkNoExplicitE scope m) (hk : ∀ a, reachable a → ScopedWalkNoExplicitE scope (k a))
        :
    ScopedWalkNoExplicitE scope (m >>= k) := by
  have eq : ExceptT.run (m >>= k) =
      (ExceptT.run m >>= fun r : Except (Sail.Error exception ⊕ ε) α =>
        match r with
        | .error e => pure (.error e)
        | .ok a => ExceptT.run (k a)) := by
    simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk]
    congr 1; funext r; cases r <;> rfl
  refine ⟨fun s res u hs h => ?_, fun {s t r} hs h => ?_⟩
  · rw [eq] at h
    obtain ⟨r0, s1, o, h⟩ := bind_ok h
    cases r0 with
    | error e =>
      simp only [Pure.pure, EStateM.pure, EStateM.Result.ok.injEq] at h
      rcases h with ⟨_, rfl⟩
      exact hm.1 s (.error e) s1 hs o
    | ok a =>
      have ⟨hp1, he1⟩ := hm.1 s (.ok a) s1 hs o
      have hs1 := hm.2 hs o
      have hr := hproj hs o
      have ⟨hp2, he2⟩ := (hk a hr).1 s1 res u hs1 h
      refine ⟨hp1.trans hp2, ?_⟩
      rw [hp1.eventDelta_append hp2]
      intro ev hev
      rcases List.mem_append.mp hev with h1 | h2
      · exact he1 ev h1
      · exact he2 ev h2
  · rw [eq] at h
    obtain ⟨r0, s1, o, h⟩ := bind_ok h
    cases r0 with
    | error e =>
      simp only [Pure.pure, EStateM.pure, EStateM.Result.ok.injEq] at h
      rcases h with ⟨_, rfl⟩
      exact hm.2 hs o
    | ok a => exact (hk a (hproj hs o)).2 (hm.2 hs o) h

theorem wneE_map {ε α β : Type} {scope : State → Prop} (f : α → β) {m : SailME ε α}
    (hm : ScopedWalkNoExplicitE scope m) : ScopedWalkNoExplicitE scope (f <$> m) := by
  have eq : ExceptT.run (f <$> m : SailME ε β) =
      (ExceptT.run m >>= fun r : Except (Sail.Error exception ⊕ ε) α => pure (r.map f)) := by
    simp only [Functor.map, ExceptT.map, ExceptT.run, ExceptT.mk]
    congr 1; funext r; cases r <;> rfl
  refine ⟨?_, ?_⟩
  · rw [eq]
    exact ScopedWalkNoExplicit.bind hm.1 hm.2 (fun r => ScopedWalkNoExplicit.pure (r.map f))
  · intro s t r hs h
    rw [eq] at h
    obtain ⟨r0, s1, h1, h2⟩ := bind_ok h
    cases h2
    exact hm.2 hs h1

theorem wneE_ite {ε α : Type} {scope : State → Prop} (c : Prop) [Decidable c]
    {a b : SailME ε α} (ha : c → ScopedWalkNoExplicitE scope a)
    (hb : ¬ c → ScopedWalkNoExplicitE scope b) :
    ScopedWalkNoExplicitE scope (if c then a else b) := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

theorem wneE_congr {ε α : Type} {scope : State → Prop} {m n : SailME ε α}
    (heq : ∀ s, scope s → ExceptT.run m s = ExceptT.run n s) (hn : ScopedWalkNoExplicitE scope n) :
    ScopedWalkNoExplicitE scope m :=
  ⟨fun s res u hs h => by rw [heq s hs] at h; exact hn.1 s res u hs h,
   fun hs h => by rw [heq _ hs] at h; exact hn.2 hs h⟩

theorem wneE_until {ε α : Type} {scope : State → Prop}
    (fuel : Nat) (cond : α → SailME ε Bool) (body : α → SailME ε α)
    (hc : ∀ a, ScopedWalkNoExplicitE scope (cond a))
    (hb : ∀ a, ScopedWalkNoExplicitE scope (body a))
    (init : α) :
    ScopedWalkNoExplicitE scope (sailUntilFuelM fuel cond init body) := by
  induction fuel generalizing init with
  | zero =>
    simp only [sailUntilFuelM]
    refine ⟨fun s res u _ h => ?_, fun _ h => ?_⟩
    · simp only [monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, ExceptT.run,
                 Functor.map, EStateM.map] at h
      cases h
    · simp only [monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, ExceptT.run,
                 Functor.map, EStateM.map] at h
      cases h
  | succ n ih =>
    simp only [sailUntilFuelM]
    refine wneE_bind (hb init) fun next => wneE_bind (hc next) fun done => ?_
    cases done
    · exact ih next
    · exact wneE_pure next

theorem wne_readReg {α : Type} {scope : State → Prop} (reg : RegisterRef Regs α) :
    ScopedWalkNoExplicit scope (ArmFull.readReg reg : SailM α) := by
  intro s res u _ h
  simp only [ArmFull.readReg, PreSail.readReg, EStateM.bind, get, getThe, MonadStateOf.get,
    EStateM.get, pure, EStateM.pure, Bind.bind] at h
  cases h
  exact ⟨EventsPrefix.refl _, fun _ he => by simp [eventDelta] at he⟩

theorem wne_unknownBool {scope : State → Prop} (label : ChoiceLabel) :
    ScopedWalkNoExplicit scope (ArmFull.undefined_bool_at label () : SailM Bool) := by
  intro s res u _ h
  simp only [ArmFull.undefined_bool_at, PreSail.undefined_bool_at, PreSail.chooseAt,
    get, getThe, MonadStateOf.get, EStateM.get, Bind.bind, EStateM.bind, Pure.pure,
        EStateM.pure] at h
  cases h
  exact ⟨EventsPrefix.refl _, fun _ he => by simp [eventDelta] at he⟩

theorem wne_unknownVec {scope : State → Prop} (label : ChoiceLabel) (n : Nat) :
    ScopedWalkNoExplicit scope (ArmFull.undefined_bitvector_at label n : SailM (BitVec n)) := by
  intro s res u _ h
  simp only [ArmFull.undefined_bitvector_at, PreSail.undefined_bitvector_at, PreSail.chooseAt,
    get, getThe, MonadStateOf.get, EStateM.get, Bind.bind, EStateM.bind, Pure.pure,
        EStateM.pure] at h
  cases h
  exact ⟨EventsPrefix.refl _, fun _ he => by simp [eventDelta] at he⟩

theorem wne_startTranslation {scope : State → Prop} (tsi : TranslationStartInfo) :
    ScopedWalkNoExplicit scope (start_translation tsi) := by
  unfold start_translation
  exact ScopedWalkNoExplicit.of_walk (WalkNoExplicit.logEvent _ (Or.inr ⟨trivial, rfl, rfl⟩))

theorem wne_endTranslation {scope : State → Prop} (ad : AddressDescriptor) :
    ScopedWalkNoExplicit scope (end_translation ad) := by
  unfold end_translation
  exact ScopedWalkNoExplicit.of_walk (WalkNoExplicit.logEvent _ (Or.inr ⟨trivial, rfl, rfl⟩))


end IsaWitness.Std.Leak
end
