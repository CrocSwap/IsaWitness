/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Exception.Internal.Frames.CacheWalkFaultRead
public import IsaWitness.ModelIface.Step.Exception.Internal.Frames.CacheWalkFaultWrite
public import IsaWitness.ModelIface.Step.Exception.Internal.Frames.CacheWalkFaultAlign
public import IsaWitness.ModelIface.Step.Exception.Internal.Frames.CacheWalkFaultTTE
public import IsaWitness.ModelIface.Step.Exception.Internal.Frames.CacheWalkFaultPermission
public import
    IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Frames.CacheWalkFaultLeaves
public import
    IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Frames.CacheWalkFaultLeaves
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.AbortSyndromeRuns
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Walk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Abt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Drive
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Irq
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Svc
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Walk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Walk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Wf
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Wf
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Core.Tools.Pilot.DemandedProjection
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.ExceptLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.FiniteControl
public import IsaWitness.ModelIface.Core.Tools.Pilot.InvariantLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.Log
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopFrame
public import IsaWitness.ModelIface.Core.Tools.Pilot.ModelInterfaceGenerator
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Core.Tools.FootprintFrame
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.CS
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.CSKeep
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Copy
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm.Field
public import
    IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Frames.CacheWalkFaultFlow
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Frames.CacheWalkFaultFlow
import IsaWitness.ModelIface.Step.DecodeEL0.CacheWalkReadiness
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.AFDB
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Feat
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Det
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Facts
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.AFDB
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsUpd
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Det
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Draws
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Endian
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Facts
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.WpDet
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.S1Top
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Igp
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Igp
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Pre
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Tail
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Choice.Defs.DeadDraw
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Choice.Defs.DeadDraw
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.RL
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.WKeep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Exception
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.Translate.Loop.StageLoopBodies

namespace IsaWitness.Std.UserView.Decode.CacheWalk
set_option autoImplicit false
private theorem frameOk_get : FrameOk (get : SailM State) :=
  fun s => ⟨s, s, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem frameOk_pure {α : Type} (a : α) : FrameOk (pure a : SailM α) :=
  fun s => ⟨a, s, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
local macro "frame_tac" : tactic => `(tactic| repeat (first
  | exact FrameOk.occ _ | exact FrameOk.undefBvAt _ _ | exact FrameOk.undefBool _
  | exact frameOk_get | exact frameOk_pure _
  | unfold undefined_ErrorState | unfold PreSail.chooseAt | unfold ArmFull.undefined_Fault
  | refine FrameOk.map _ ?_ | refine FrameOk.bind ?_ (fun _ => ?_)))

set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- Returned stage-one faults and the normal descriptor carry the result separately. -/
def HostStageOnePost (acc : AccessDescriptor) (r : FaultRecord × AddressDescriptor) : Prop :=
  (r.1.statuscode = .Fault_None → IsFault r.2 = false) ∧
    (r.1.statuscode ≠ .Fault_None → TranslationFaultShape r.1 ∧ r.1.access = acc)

private theorem OkE.iteWith {ε α : Type} {a b : SailME ε α} {s : State}
    {p : α → State → Prop} {e : ε → State → Prop} {cond : Prop} [Decidable cond]
    (yes : cond → OkE a s p e) (no : ¬cond → OkE b s p e) : OkE (if cond then a else b) s p e := by
  split
  · exact yes ‹_›
  · exact no ‹_›

private theorem memSwap_fault_frame (f : FaultRecord) (old new : BitVec 64) (ee : BitVec 1)
    (acc : AccessDescriptor) (ad : AddressDescriptor) (ti : TranslationInfo) (s : State)
    (rmeOff : featureAt s.regs .FEAT_RME = false) :
    OkAt (AArch64_MemSwapTableDesc f old new ee acc ad ti) s
      (fun result t => result.1 = f ∧ walkSnapshot t = walkSnapshot s) := by
  unfold AArch64_MemSwapTableDesc
  refine OkE.run ?_
  refine OkE.bind (p := fun _ t => t.regs = s.regs) (OkE.ofRunsE (RunsE.map _ (RunsE.bind
    (RunsE.liftFrame (FrameOk.occ _) fun _ _ a =>
      RunsE.liftFrame (FrameOk.undefBvAt _ _) fun _ _ b => b.1.trans a.1)))) ?_
  intro _ t1 g1
  refine OkE.bind (p := fun _ t => t.regs = s.regs) (OkE.ofRunsE (RunsE.bind
    (RunsE.liftFrame (FrameOk.occ _) fun _ _ a =>
      RunsE.liftFrame (FrameOk.undefBool _) fun _ _ b => b.1.trans (a.1.trans g1)))) ?_
  intro isWrite t2 g2
  have rme : HaveRME () t2 = .ok false t2 := by
    rw [HaveRME, IsaWitness.Std.Exception.isFeatureImplemented_run, g2, rmeOff]
  refine OkE.bind (p := fun b t => b = false ∧ t = t2)
    (OkE.ofRunsE (RunsE.lift ⟨false, t2, rme, rfl, rfl⟩)) ?_
  intro b current ⟨got, atState⟩
  subst b
  subst current
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  refine OkE.bind (p := fun _ t => t.regs = s.regs) (OkE.ofRunsE (RunsE.map _ (RunsE.bind
    (RunsE.liftFrame (FrameOk.occ _) fun _ _ a =>
      RunsE.liftFrame (FrameOk.undefBvAt _ _) fun _ _ b => b.1.trans (a.1.trans g2))))) ?_
  intro _ t3 g3
  refine OkE.bind (p := fun _ t => t.regs = s.regs) (OkE.ofRunsE (RunsE.bind
    (RunsE.liftFrame (FrameOk.occ _) fun _ _ a =>
      RunsE.liftFrame (by unfold undefined_PhysMemRetStatus; frame_tac)
        fun _ _ b => b.1.trans (a.1.trans g3)))) ?_
  intro _ t4 g4
  refine OkE.bind (p := fun result t => result.1 = CreatePhysMemRetStatus .Fault_None ∧
      walkSnapshot t = walkSnapshot s)
    (OkE.map _ (OkE.lift fun r u actual => ⟨physRead_noFault ad _ acc (some ti) _ _ _ actual,
      (success_projection walkSnapshot _ (cacheRead_snapshot ad _ acc (some ti)) t4 u r
          actual).trans
        (congrArg (IsaWitness.Std.Footprint.restore walkWrites default) g4)⟩)) ?_
  rintro result t5 ⟨status, g5⟩
  simp only [status, show IsFault__2 (CreatePhysMemRetStatus .Fault_None) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, pure_bind]
  refine OkE.ite ?_ ?_
  · refine OkE.bind (p := fun status t => status = CreatePhysMemRetStatus .Fault_None ∧
        walkSnapshot t = walkSnapshot s)
      (OkE.lift fun r u actual => ⟨physWrite_noFault ad _ acc (some ti) _ _ _ _ actual,
        (success_projection walkSnapshot _ (cacheWrite_snapshot ad _ acc (some ti) _) t5 u r
            actual).trans g5⟩) ?_
    rintro _ _ ⟨rfl, g6⟩
    simp only [show IsFault__2 (CreatePhysMemRetStatus .Fault_None) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact OkE.pure ⟨rfl, g6⟩
  · exact OkE.pure ⟨rfl, g5⟩


abbrev Snapshot (s t : State) : Prop := walkSnapshot t = walkSnapshot s

/-- Verbatim from `Arch.Translate.Defs.L2.Loop` (not in the Arch interface). -/
abbrev S1Tup := AccessDescriptor × AddressDescriptor × BitVec 128 × FaultRecord × BitVec 128 ×
    BitVec 128 × Bool ×
  Bool × TTWState

private theorem frameLift {ε α : Type} {a : SailM α} {s : State}
    {q : α → Prop} {returned : ε → State → Prop}
    (frame : Preserves walkSnapshot a) (post : OkAt a s (fun v _ => q v)) :
    OkE (liftM a : SailME ε α) s (fun v t => Snapshot s t ∧ q v) returned :=
  OkE.lift fun v t actual => ⟨success_projection walkSnapshot a frame s t v actual, post v t actual⟩

private theorem snapRegs {s t : State} (h : t.regs = s.regs) : Snapshot s t :=
  congrArg (IsaWitness.Std.Footprint.restore walkWrites default) h

private theorem snapshotTlb {s t : State} (h : Snapshot s t) :
    Register.__tlb_enabled.get t.regs = Register.__tlb_enabled.get s.regs := by
  rw [← (walkReg_eq s.regs t.regs).trans (patch_actual h)]
  rfl

private theorem snapshotRme {s t : State} (h : Snapshot s t) :
    featureAt t.regs .FEAT_RME = featureAt s.regs .FEAT_RME := by
  rw [← (walkReg_eq s.regs t.regs).trans (patch_actual h)]
  rfl

private def FaultCode (f : FaultRecord) : Prop :=
  f.statuscode = .Fault_Translation ∨ f.statuscode = .Fault_AddressSize ∨
  f.statuscode = .Fault_AccessFlag ∨ f.statuscode = .Fault_Permission ∨ f.statuscode =
      .Fault_Alignment

private def LoopFault (acc : AccessDescriptor) (f : FaultRecord) : Prop :=
  FaultFields acc f ∧ (f.statuscode = .Fault_None ∨ FaultLevel f.level ∧ FaultCode f)

private def WalkResult (acc : AccessDescriptor) (f : FaultRecord) : Prop :=
  FaultFields acc f ∧ FaultLevel f.level ∧ (f.statuscode = .Fault_None ∨ FaultCode f)

private theorem LoopFault.ready {f : FaultRecord} {acc : AccessDescriptor}
    (h : LoopFault acc f) (noLs64 : acc.ls64 = false) (fault : f.statuscode ≠ .Fault_None) :
    TranslationFaultShape f ∧ f.access = acc := by
  obtain ⟨⟨access, stage, gpc⟩, none | ⟨⟨lo, hi⟩, code⟩⟩ := h
  · exact (fault none).elim
  · exact ⟨⟨code, lo, hi, stage, gpc, access.symm ▸ noLs64⟩, access⟩

private theorem WalkResult.align {f : FaultRecord} {acc : AccessDescriptor} (h : WalkResult acc f)
    (alignment : Bool) : WalkResult acc
        (if alignment then { f with statuscode := .Fault_Alignment } else f) := by
  cases alignment
  · exact h
  · exact ⟨h.1, h.2.1, .inr (.inr (.inr (.inr (.inr rfl))))⟩

private theorem WalkResult.permission {f actual : FaultRecord} {acc : AccessDescriptor}
    (h : WalkResult acc f) (level : actual.level = f.level) (fields : FaultFields f.access actual)
    (status : actual.statuscode = f.statuscode ∨ actual.statuscode = .Fault_Permission) :
    WalkResult acc actual := by
  obtain ⟨access, stage, gpc⟩ := fields
  refine ⟨⟨access.trans h.1.1, stage, gpc⟩, level.symm ▸ h.2.1, ?_⟩
  rcases status with same | perm
  · simpa only [FaultCode, same] using h.2.2
  · exact .inr (.inr (.inr (.inr (.inl perm))))

private theorem WalkResult.loop {f : FaultRecord} {acc : AccessDescriptor} (h : WalkResult acc f) :
    LoopFault acc f :=
  ⟨h.1, h.2.2.elim Or.inl (fun code => .inr ⟨h.2.1, code⟩)⟩

/-- TLB modelling and Realm Management Extension are disabled through the host walk. -/
def WalkOff (s : State) : Prop :=
  Register.__tlb_enabled.get s.regs = false ∧ featureAt s.regs .FEAT_RME = false

theorem WalkOff.keep {s t : State} (off : WalkOff s) (frame : Snapshot s t) : WalkOff t :=
  ⟨(snapshotTlb frame).trans off.1, (snapshotRme frame).trans off.2⟩

/-- Descriptor-update retries keep the release controls and any earlier architectural fault. -/
private def LoopInvariant (acc : AccessDescriptor) (vals : S1Tup) (t : State) : Prop :=
  WalkOff t ∧ LoopFault acc vals.2.2.2.1

private theorem s1_loop_fault_step_with_leaf (leaf : TTWState → Prop) (wp : S1TTWParams)
    (acc : AccessDescriptor)
    (va : BitVec 64) (aligned : Bool) (noFetch : (acc.acctype == .AccessType_IFETCH) = false)
    (noLs64 : acc.ls64 = false) (d128 : wp.d128 = 0#1)
    (walk : ∀ f t, WalkOff t → LoopFault acc f →
      OkAt (AArch64_S1Walk f wp va .Regime_EL20 acc 64) t (fun result u =>
        WalkOff u ∧ WalkResult acc result.1 ∧
          (result.1.statuscode = .Fault_None → leaf result.2.2.1)))
    (vals : S1Tup) (s : State) (input : LoopInvariant acc vals s) :
    OkE (s1_loop0_body .Regime_EL20 va aligned acc wp wp.txsz.toNat wp.txsz.toNat vals) s
      (fun v u => LoopInvariant acc v u ∧ leaf v.2.2.2.2.2.2.2.2)
      (fun r _ => HostStageOnePost acc r ∧ r.1.statuscode ≠ .Fault_None) := by
  obtain ⟨da, dip, descriptor, f, md, nd, b1, b2, ws⟩ := vals
  obtain ⟨frame0, f0⟩ := input
  unfold s1_loop0_body
  simp only [Int.lt_irrefl, gt_iff_lt, decide_false, Bool.false_eq_true, ↓reduceIte, d128,
    BitVec.reduceBEq]
  refine OkE.bind (p := fun v t => WalkOff t ∧ WalkResult acc v.2.2.1 ∧
    (v.2.2.1.statuscode = .Fault_None → leaf v.2.2.2)) ?_ ?_
  · refine OkE.bind (OkE.lift (walk f s frame0 f0)) fun value t h => ?_
    exact OkE.pure h
  · rintro ⟨ipa, desc, fault, st⟩ t ⟨frame, good, hasLeaf⟩
    dsimp only at good ⊢
    refine OkE.bind (p := fun v u => WalkOff u ∧ LoopFault acc v.2.1 ∧ leaf st) ?_ ?_
    · apply OkE.iteWith
      · intro br
        refine OkE.skip fun bad _ => OkE.returned ?_
        have ne : fault.statuscode ≠ .Fault_None := by
          intro h
          rw [h] at br
          cases br
        exact ⟨⟨fun h => (ne h).elim, good.loop.ready noLs64⟩, ne⟩
      · intro normal
        have clean : fault.statuscode = .Fault_None := by
          generalize fault.statuscode = code at normal ⊢
          cases code <;> first | rfl | contradiction
        have leafOK := hasLeaf clean
        simp only [noFetch, Bool.false_eq_true, ↓reduceIte, pure_bind]
        refine OkE.bind (frameLift (cacheAlign_snapshot acc aligned wp.ntlsmd st.memattrs)
          (fun _ _ _ => trivial)) ?_
        rintro misaligned u ⟨alignFrame, _⟩
        let current := if misaligned then { fault with statuscode := Fault.Fault_Alignment } else
            fault
        have safe := good.align misaligned
        change WalkResult acc current at safe
        refine OkE.bind (p := fun f next => WalkOff next ∧ WalkResult acc f) ?_ ?_
        · apply OkE.ite
          · refine OkE.lift fun f v actual => ?_
            have retain := success_projection walkSnapshot _ (cachePerm_snapshot current st wp acc)
                u v f actual
            obtain ⟨level, fields, code⟩ :=
              permission_fault_fields current .Regime_EL20 st wp acc safe.1.2.1 safe.1.2.2 noFetch u
                  f v actual
            exact ⟨frame.keep (retain.trans alignFrame), safe.permission level fields code⟩
          · exact OkE.pure ⟨frame.keep alignFrame, safe⟩
        · rintro next v ⟨nextFrame, nextSafe⟩
          refine OkE.bind (p := fun _ after => Snapshot v after) ?_ ?_
          · apply OkE.ite
            · exact OkE.ofRunsE (RunsE.lift (Runs.regsRuns (afAllowed_ok next v) rfl
                (fun _ _ g _ => snapRegs g.1)))
            · exact OkE.pure rfl
          · intro af q qFrame
            refine OkE.bind (p := fun _ after => Snapshot q after) ?_ ?_
            · apply OkE.ofRunsE
              refine RunsE.bind
                  (RunsE.lift (Runs.regsRuns (dbAllowed_ok next q) rfl fun _ _ g _ => ?_))
              exact RunsE.pure (snapRegs g.1)
            · intro db w wFrame
              have beforeCas := nextFrame.keep (wFrame.trans qFrame)
              refine OkE.bind (p := fun v u => WalkOff u ∧ LoopFault acc v.2.1) ?_ ?_
              · apply OkE.ite
                · refine OkE.bind (p := fun _ after => after.regs = w.regs)
                    (OkE.ofRunsE (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ _ a =>
                      RunsE.liftFrame (FrameOk.undefAD _) fun _ _ b => b.1.trans a.1))) ?_
                  intro _ draw drawFrame
                  refine OkE.bind (frameLift (cacheTTE_snapshot acc) (fun _ _ _ => trivial)) ?_
                  rintro tableAccess before ⟨tteFrame, _⟩
                  have prior := beforeCas.keep (tteFrame.trans (snapRegs drawFrame))
                  simp only [show (Regime.Regime_EL20 == .Regime_EL10) = false from rfl,
                    Bool.false_eq_true, ↓reduceIte, pure_bind]
                  refine OkE.bind (p := fun r u => r.1 = next ∧ WalkOff u) ?_ ?_
                  · refine OkE.bind (OkE.lift (memSwap_fault_frame _ _ _ _ _ _ _ before prior.2)) ?_
                    rintro ⟨changed, value⟩ after ⟨follows, casFrame⟩
                    exact OkE.pure ⟨follows, prior.keep casFrame⟩
                  · rintro ⟨changed, value⟩ after ⟨follows, afterOff⟩
                    dsimp only at follows ⊢
                    subst changed
                    exact OkE.pure ⟨afterOff, nextSafe.loop⟩
                · exact OkE.pure ⟨beforeCas, nextSafe.loop⟩
              · rintro _ finish result
                exact OkE.pure ⟨result.1, result.2, leafOK⟩
    · rintro _ finish result
      exact OkE.pure ⟨⟨result.1, result.2.1⟩, result.2.2⟩

private theorem s1_loop_fault_step (wp : S1TTWParams) (acc : AccessDescriptor)
    (va : BitVec 64) (aligned : Bool) (noFetch : (acc.acctype == .AccessType_IFETCH) = false)
    (noLs64 : acc.ls64 = false) (d128 : wp.d128 = 0#1)
    (walk : ∀ f t, WalkOff t → LoopFault acc f →
      OkAt (AArch64_S1Walk f wp va .Regime_EL20 acc 64) t (fun result u =>
        WalkOff u ∧ WalkResult acc result.1))
    (vals : S1Tup) (s : State) (input : LoopInvariant acc vals s) :
    OkE (s1_loop0_body .Regime_EL20 va aligned acc wp wp.txsz.toNat wp.txsz.toNat vals) s
      (LoopInvariant acc) (fun r _ => HostStageOnePost acc r) := by
  have stronger := s1_loop_fault_step_with_leaf (fun _ => True) wp acc va aligned noFetch noLs64
      d128
    (fun f t controls carry out u actual =>
      let h := walk f t controls carry out u actual
      ⟨h.1, h.2, fun _ => True.intro⟩) vals s input
  intro result t actual
  have post := stronger result t actual
  rcases result with (error | returned) | normal
  · exact post
  · exact post.1
  · exact post.1


/-- A physical descriptor fetch in the RME-off walk returns its input fault record. -/
private theorem fetchDescriptor64_fault_frame (ee : BitVec 1) (ad : AddressDescriptor)
    (acc : AccessDescriptor)
    (fault : FaultRecord) (info : TranslationInfo) (s : State)
    (rmeOff : featureAt s.regs .FEAT_RME = false) :
    OkAt (FetchDescriptor ee ad acc fault 64 info) s
      (fun r t => r.1 = fault ∧ walkSnapshot t = walkSnapshot s) := by
  unfold FetchDescriptor
  refine OkE.run ?_
  refine OkE.bind (p := fun _ t => t = s) ?_ ?_
  · exact OkE.ofRunsE ⟨.ok (), s, rfl, rfl⟩
  · intro _ t eq
    subst t
    refine OkE.bind (p := fun _ t => t.regs = s.regs) (OkE.ofRunsE (RunsE.map _ (RunsE.bind
      (RunsE.liftFrame (FrameOk.occ _) fun _ _ a =>
        RunsE.liftFrame (FrameOk.undefBvAt _ _) fun _ _ b => b.1.trans a.1)))) ?_
    intro _ t1 g1
    have rme : HaveRME () t1 = .ok false t1 := by
      rw [HaveRME, IsaWitness.Std.Exception.isFeatureImplemented_run, g1, rmeOff]
    refine OkE.bind (p := fun b t => b = false ∧ t = t1)
      (OkE.ofRunsE (RunsE.lift ⟨false, t1, rme, rfl, rfl⟩)) ?_
    intro value current ⟨boolEq, stateEq⟩
    subst value
    subst current
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    refine OkE.bind (p := fun _ t => t.regs = s.regs) (OkE.ofRunsE (RunsE.bind
      (RunsE.liftFrame (FrameOk.occ _) fun _ _ a =>
        RunsE.liftFrame (by unfold undefined_PhysMemRetStatus; frame_tac)
          fun _ _ b => b.1.trans (a.1.trans g1)))) ?_
    intro _ t2 g2
    refine OkE.bind (p := fun r t => r.1 = CreatePhysMemRetStatus .Fault_None ∧
        walkSnapshot t = walkSnapshot s)
      (OkE.map _ (OkE.lift fun r u actual => ⟨physRead_noFault ad _ acc (some info) _ _ _ actual,
        (success_projection walkSnapshot _ (cacheRead_snapshot ad _ acc (some info)) t2 u r
            actual).trans
          (snapRegs g2)⟩)) ?_
    rintro result t3 ⟨status, g3⟩
    simp only [status, show IsFault__2 (CreatePhysMemRetStatus .Fault_None) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact OkE.pure ⟨rfl, g3⟩


end IsaWitness.Std.UserView.Decode.CacheWalk
end
