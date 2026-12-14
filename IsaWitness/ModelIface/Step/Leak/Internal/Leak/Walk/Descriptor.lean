/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Pair
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Devices
public import IsaWitness.ModelIface.Step.Exception.Internal.Frames.CacheWalkFaultLoop
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Draws
public import IsaWitness.ModelIface.Core.Tools.Quiet
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Endian
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.MPAM
public import IsaWitness.ModelIface.Step.Exception.Internal.Frames.CacheWalkFaultRead
public import IsaWitness.ModelIface.Step.Exception.Internal.Frames.CacheWalkFaultWrite
public import IsaWitness.ModelIface.Step.Exception.Internal.Frames.S1WalkFrames
public import IsaWitness.ModelIface.Step.Shims

/-! Paired descriptor fetch and update under the walk controls. -/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Leak
open IsaWitness.Std.UserView.Decode.CacheWalk
set_option autoImplicit false
set_option maxHeartbeats 350000

theorem rmeOffRun {s : IsaWitness.Std.State} (off : WalkOff s) :
    HaveRME () s = .ok false s := by
  rw [HaveRME, Exception.isFeatureImplemented_run, off.2]

theorem tlbOffRun {s : IsaWitness.Std.State} (off : WalkOff s) :
    (ArmFull.readReg Register.__tlb_enabled : SailM Bool) s = .ok false s := by
  change EStateM.Result.ok (Register.__tlb_enabled.get s.regs) s = .ok false s
  rw [off.1]

theorem offScopeTransfer {s t : IsaWitness.Std.State} (h : UserContentRegsEq s.regs t.regs)
    (off : WalkOff s) : WalkOff t := by
  have tlb := congrArg Register.__tlb_enabled.get h
  change Register.__tlb_enabled.get t.regs = Register.__tlb_enabled.get s.regs at tlb
  have feat := congrArg Regs.FeatureImpl h
  change t.regs.FeatureImpl = s.regs.FeatureImpl at feat
  exact ⟨tlb.trans off.1, (featureAt_congr feat .FEAT_RME).trans off.2⟩

theorem scopedRmeOff {α : Type} (yes no : SailM α) (h : ScopedChecked WalkOff no) :
    ScopedChecked WalkOff (do if ← HaveRME () then yes else no) :=
  scopedCongr (fun s off => by
    simp only [Bind.bind, EStateM.bind, rmeOffRun off, Bool.false_eq_true, ↓reduceIte]) h

theorem scopedTlbOff {α : Type} (yes no : SailM α) (h : ScopedChecked WalkOff no) :
    ScopedChecked WalkOff (do if ← ArmFull.readReg Register.__tlb_enabled then yes else no) :=
  scopedCongr (fun s off => by
    simp only [Bind.bind, EStateM.bind, tlbOffRun off, Bool.false_eq_true, ↓reduceIte]) h
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate.Proof
open IsaWitness.Std.UserView.Decode.CacheWalk
set_option autoImplicit false
set_option maxHeartbeats 800000

def fetchOff (ee : BitVec 1) (wa : AddressDescriptor) (acc : AccessDescriptor)
    (fault : FaultRecord) (n : Nat) (ti : TranslationInfo) : SailM (FaultRecord × BitVec n) := do
  ArmFull.assert (((n == 32) || (n == 64)) || (n == 128))
      "sail-inputs/03-v8_base.sail:19945.41-19945.42"
  let _ ← PreSail.occLabel 1244
  let _ ← PreSail.occLabel 1245
  let read ← PhysMemRead wa (Sail.Int.toNatChecked (Int.ediv n 8)) acc (some ti)
  let word : BitVec (8 * (n / 8)) := Sail.BitVec.castWidth read.2
  let value : BitVec n := Sail.BitVec.castWidth word
  pure (fault, if ee == 1#1 then reverse_endianness value else value)

theorem fetchOff_run (ee : BitVec 1) (wa : AddressDescriptor) (acc : AccessDescriptor)
    (fault : FaultRecord) (n : Nat) (ti : TranslationInfo) (s : IsaWitness.Std.State)
        (off : WalkOff s) :
    FetchDescriptor ee wa acc fault n ti s = fetchOff ee wa acc fault n ti s := by
  have rme (t : IsaWitness.Std.State) (hr : t.regs = s.regs) : HaveRME () t = .ok false t :=
    rmeOffRun (by simpa only [WalkOff, hr] using off)
  unfold FetchDescriptor fetchOff
  simp only [SailME.run, PreSail.PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.lift,
             ExceptT.bindCont,
    Bind.bind, EStateM.bind, ExceptT.bind, liftM, monadLift, MonadLift.monadLift, assert,
        PreSail.assert,
    Pure.pure, EStateM.pure, ExceptT.pure, Functor.map, EStateM.map, ExceptT.map]
  by_cases sizeOk : (((n == 32) || (n == 64)) || (n == 128)) = true
  · simp only [sizeOk, ite_true, EStateM.pure]
    simp only [PreSail.occLabel, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
               EStateM.bind, EStateM.map,
      EStateM.pure, ExceptT.bindCont, undefined_bitvector_at, PreSail.undefined_bitvector_at,
          PreSail.chooseAt,
      get, getThe, MonadStateOf.get, EStateM.get, Bind.bind, Pure.pure, pure]
    simp (disch := rfl) only [rme]
    simp only [Bool.false_eq_true, ite_false, EStateM.bind, EStateM.map, EStateM.pure,
               ExceptT.bindCont,
      EStateM.modifyGet, (Quiet.physMemRetStatus _).eq]
    let occ := s.choiceOcc.insert 1244 (s.choiceOcc.getD 1244 0 + 1)
    generalize hr : PhysMemRead wa (Sail.Int.toNatChecked (Int.ediv n 8)) acc (some ti)
      { s with choiceOcc := occ.insert 1245 (occ.getD 1245 0 + 1) } = response
    cases response with
    | error e t => rfl
    | ok value t =>
      have status := physMemRead_success_status hr
      obtain ⟨st, bits⟩ := value
      change st = CreatePhysMemRetStatus .Fault_None at status
      subst st
      have clear : IsFault__2 (CreatePhysMemRetStatus .Fault_None) = false := rfl
      simp only [EStateM.pure, EStateM.bind, ExceptT.bindCont, clear, Bool.false_eq_true, ite_false]
  · simp only [sizeOk, MonadExcept.throw]
    rfl

theorem checkedFetchDescriptor (ee : BitVec 1) (wa : AddressDescriptor) (acc : AccessDescriptor)
    (fault : FaultRecord) (n : Nat) (ti : TranslationInfo)
    (gicDescriptor : Checked (CreateAccDescGPR .MemOp_LOAD false true false)) :
    ScopedChecked WalkOff (FetchDescriptor ee wa acc fault n ti) := by
  refine scopedCongr (fetchOff_run ee wa acc fault n ti) (checkedToScoped ?_)
  unfold fetchOff
  refine checkedBind (checkedAssert _ _) fun _ => checkedBind (pairedOccLabel _) fun _ =>
    checkedBind (pairedOccLabel _) fun _ =>
      checkedBind (checkedPhysMemReadWithDevices _ _ _ _ gicDescriptor) fun _ => pairedPure _
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate.Proof
open IsaWitness.Std.UserView.Decode.CacheWalk
set_option autoImplicit false
set_option maxHeartbeats 850000

def swapOff {n : Nat} (f : FaultRecord) (old new : BitVec n) (ee : BitVec 1)
    (acc : AccessDescriptor) (ad : AddressDescriptor) (ti : TranslationInfo) : SailM
        (FaultRecord × BitVec n) :=
      do
  let _ ← PreSail.occLabel 1406
  let _ ← PreSail.occLabel 1407
  let _ ← PreSail.occLabel 1408
  let _ ← PreSail.occLabel 1409
  let size := Sail.Int.toNatChecked (Int.ediv (Sail.BitVec.length old) 8)
  let pair ← PhysMemRead ad size acc (some ti)
  let raw : BitVec (8 * (n / 8)) := Sail.BitVec.castWidth pair.2
  let value : BitVec n := Sail.BitVec.castWidth raw
  let observed := if ee == 1#1 then reverse_endianness value else value
  if observed == old then
    let ordered := if ee == 1#1 then reverse_endianness new else new
    let _ ← PhysMemWrite ad size acc (some ti) (Sail.BitVec.castWidth ordered)
    pure (f, new)
  else
    pure (f, observed)

theorem swapOff_run {n : Nat} (f : FaultRecord) (old new : BitVec n) (ee : BitVec 1)
    (acc : AccessDescriptor) (ad : AddressDescriptor) (ti : TranslationInfo)
    (s : IsaWitness.Std.State) (off : WalkOff s) :
    AArch64_MemSwapTableDesc f old new ee acc ad ti s = swapOff f old new ee acc ad ti s := by
  have rme (t : IsaWitness.Std.State) (hr : t.regs = s.regs) : HaveRME () t = .ok false t :=
    rmeOffRun (by simpa only [WalkOff, hr] using off)
  unfold AArch64_MemSwapTableDesc swapOff
  simp only [SailME.run, PreSail.PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.lift,
             ExceptT.bindCont,
    Bind.bind, EStateM.bind, ExceptT.bind, liftM, monadLift, MonadLift.monadLift,
    Pure.pure, ExceptT.pure, Functor.map, EStateM.map, ExceptT.map]
  simp only [PreSail.occLabel, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, EStateM.bind,
             EStateM.map,
    EStateM.pure, ExceptT.bindCont, undefined_bitvector_at, PreSail.undefined_bitvector_at,
        undefined_bool_at, PreSail.undefined_bool_at,
    PreSail.chooseAt,
    get, getThe, MonadStateOf.get, EStateM.get, Bind.bind, Pure.pure, pure]
  simp (disch := rfl) only [rme]
  simp only [Bool.false_eq_true, ite_false, EStateM.bind, EStateM.map, EStateM.pure,
             ExceptT.bindCont,
    EStateM.modifyGet, EStateM.get, (Quiet.physMemRetStatus _).eq]
  let c₁ := s.choiceOcc.insert 1406 (s.choiceOcc.getD 1406 0 + 1)
  let c₂ := c₁.insert 1407 (c₁.getD 1407 0 + 1)
  let c₃ := c₂.insert 1408 (c₂.getD 1408 0 + 1)
  let c₄ := c₃.insert 1409 (c₃.getD 1409 0 + 1)
  let size := Sail.Int.toNatChecked (Int.ediv (Sail.BitVec.length old) 8)
  generalize hr : PhysMemRead ad size acc (some ti) { s with choiceOcc := c₄ } = response
  cases response with
  | error e t => rfl
  | ok value t =>
    have status := physMemRead_success_status hr
    obtain ⟨st, bits⟩ := value
    change st = CreatePhysMemRetStatus .Fault_None at status
    subst st
    have clear : IsFault__2 (CreatePhysMemRetStatus .Fault_None) = false := rfl
    simp only [EStateM.pure, EStateM.bind, ExceptT.bindCont, clear, Bool.false_eq_true, ite_false]
    let raw : BitVec (8 * (n / 8)) := Sail.BitVec.castWidth bits
    let word : BitVec n := Sail.BitVec.castWidth raw
    let observed := if ee == 1#1 then reverse_endianness word else word
    generalize same : (observed == old) = hit
    cases hit with
    | true =>
      simp only [ite_true, EStateM.bind, EStateM.map]
      let ordered := if ee == 1#1 then reverse_endianness new else new
      generalize hw : PhysMemWrite ad size acc (some ti) (Sail.BitVec.castWidth ordered) t =
          response
      cases response with
      | error e u => rfl
      | ok status u =>
        have clean := physMemWrite_success_status hw
        subst status
        simp only [EStateM.pure, EStateM.bind, ExceptT.bindCont, clear, Bool.false_eq_true,
                   ite_false]
    | false => simp only [Bool.false_eq_true, ite_false, EStateM.pure]

theorem checkedSwapTableDescriptor {n : Nat} (f : FaultRecord) (old new : BitVec n) (ee : BitVec 1)
    (acc : AccessDescriptor) (ad : AddressDescriptor) (ti : TranslationInfo)
    (gicDescriptor : Checked (CreateAccDescGPR .MemOp_LOAD false true false)) :
    ScopedChecked WalkOff (AArch64_MemSwapTableDesc f old new ee acc ad ti) := by
  refine scopedCongr (swapOff_run f old new ee acc ad ti) (checkedToScoped ?_)
  unfold swapOff
  refine checkedBind (pairedOccLabel _) fun _ => checkedBind (pairedOccLabel _) fun _ =>
    checkedBind (pairedOccLabel _) fun _ => checkedBind (pairedOccLabel _) fun _ =>
      checkedBind (checkedPhysMemReadWithDevices _ _ _ _ gicDescriptor) fun _ => ?_
  dsimp only
  repeat first
  | exact checkedBind (checkedPhysMemWriteWithDevices _ _ _ _ _) (fun _ => pairedPure _)
  | exact pairedPure _
  | split
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.Decode.CacheWalk
set_option autoImplicit false
set_option maxHeartbeats 350000

theorem gicDescriptor : Checked (CreateAccDescGPR .MemOp_LOAD false true false) :=
  checkedGicDescriptorFromQueries C6WalkQueryLeaf.ArmFull.Functions.SecurityStateAtEL
    C6WalkQueryLeaf.genMpamGpr

theorem walkFetchDescriptor (ee : BitVec 1) (address : AddressDescriptor)
    (access : AccessDescriptor)
    (fault : FaultRecord) (bits : Nat) (info : TranslationInfo) :
    ScopedChecked WalkOff (FetchDescriptor ee address access fault bits info) :=
  checkedFetchDescriptor ee address access fault bits info gicDescriptor

theorem walkSwapDescriptor {bits : Nat} (fault : FaultRecord) (old new : BitVec bits)
    (ee : BitVec 1)
    (access : AccessDescriptor) (address : AddressDescriptor) (info : TranslationInfo) :
    ScopedChecked WalkOff (AArch64_MemSwapTableDesc fault old new ee access address info) :=
  checkedSwapTableDescriptor fault old new ee access address info gicDescriptor
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.Decode.CacheWalk
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.UserView.Decode.CacheWalk
set_option autoImplicit false
set_option maxHeartbeats 450000

theorem keepsAssert (test : Bool) (msg : String) : KeepsScope WalkOff (ArmFull.assert test msg) :=
  by
  cases test
  · intro s t v h ran
    cases ran
  · exact (scopedPure ()).2

theorem keepsOcc (site : Nat) : KeepsScope WalkOff (PreSail.occLabel site : SailM _) := by
  intro s t label h ran
  cases ran
  exact h

theorem keepsRead (address : AddressDescriptor) (n : Nat) (access : AccessDescriptor)
    (info : Option TranslationInfo) : KeepsScope WalkOff (PhysMemRead address n access info) :=
  fun h ran => h.keep (success_projection walkSnapshot _ (cacheRead_snapshot address n access info)
                       _ _ _ ran)

theorem keepsWrite (address : AddressDescriptor) (n : Nat) (access : AccessDescriptor)
    (info : Option TranslationInfo) (value : BitVec (8 * n)) :
    KeepsScope WalkOff (PhysMemWrite address n access info value) :=
  fun h ran => h.keep (success_projection walkSnapshot _
                       (cacheWrite_snapshot address n access info value) _ _ _ ran)

theorem keepsWalkFetch (ee : BitVec 1) (address : AddressDescriptor) (access : AccessDescriptor)
    (fault : FaultRecord) (n : Nat) (info : TranslationInfo) :
    KeepsScope WalkOff (FetchDescriptor ee address access fault n info) := by
  intro s t value h ran
  rw [fetchOff_run ee address access fault n info s h] at ran
  have frame : KeepsScope WalkOff (fetchOff ee address access fault n info) := by
    unfold fetchOff
    exact keepsScopeBind (keepsAssert _ _) fun _ =>
      keepsScopeBind (keepsOcc _) fun _ => keepsScopeBind (keepsOcc _) fun _ =>
        keepsScopeBind (keepsRead _ _ _ _) fun _ => (scopedPure _).2
  exact frame h ran

theorem keepsWalkSwap {n : Nat} (fault : FaultRecord) (old new : BitVec n) (ee : BitVec 1)
    (access : AccessDescriptor) (address : AddressDescriptor) (info : TranslationInfo) :
    KeepsScope WalkOff (AArch64_MemSwapTableDesc fault old new ee access address info) := by
  intro s t value h ran
  rw [swapOff_run fault old new ee access address info s h] at ran
  have frame : KeepsScope WalkOff (swapOff fault old new ee access address info) := by
    unfold swapOff
    refine keepsScopeBind (keepsOcc _) fun _ => keepsScopeBind (keepsOcc _) fun _ =>
      keepsScopeBind (keepsOcc _) fun _ => keepsScopeBind (keepsOcc _) fun _ =>
        keepsScopeBind (keepsRead _ _ _ _) fun _ => ?_
    dsimp only
    repeat first
    | exact keepsScopeBind (keepsWrite _ _ _ _ _) (fun _ => (scopedPure _).2)
    | exact (scopedPure _).2
    | split
  exact frame h ran


theorem scopedFetchE {ε : Type} (ee : BitVec 1) (address : AddressDescriptor)
    (access : AccessDescriptor)
    (fault : FaultRecord) (n : Nat) (info : TranslationInfo) :
    ScopedE WalkOff
        (liftM (FetchDescriptor ee address access fault n info) : SailME ε (FaultRecord × BitVec n))
            :=
  scopedLiftE (walkFetchDescriptor ee address access fault n info)
      (keepsWalkFetch ee address access fault n info)

theorem scopedSwapE {ε : Type} {n : Nat} (fault : FaultRecord) (old new : BitVec n) (ee : BitVec 1)
    (access : AccessDescriptor) (address : AddressDescriptor) (info : TranslationInfo) :
    ScopedE WalkOff (liftM (AArch64_MemSwapTableDesc fault old new ee access address info) :
      SailME ε (FaultRecord × BitVec n)) :=
  scopedLiftE (walkSwapDescriptor fault old new ee access address info)
      (keepsWalkSwap fault old new ee access address info)
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.Decode.CacheWalk
open IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false
set_option maxHeartbeats 400000

theorem scopedLiftSnapshot {ε α : Type} {m : SailM α}
    (h : Checked m) (frame : Preserves walkSnapshot m) :
    ScopedE WalkOff (liftM m : SailME ε α) :=
  scopedLiftE (checkedToScoped h) (fun off actual =>
    off.keep (success_projection walkSnapshot _ frame _ _ _ actual))

theorem scopedECongr {ε α : Type} {scope : IsaWitness.Std.State → Prop}
    {m n : SailME ε α} (eq : ∀ s, scope s → ExceptT.run m s = ExceptT.run n s)
        (h : ScopedE scope n) :
    ScopedE scope m := by
  refine ⟨scopedCongr eq h.1, ?_⟩
  intro s t value hs ran
  rw [eq s hs] at ran
  exact h.2 hs ran

theorem scopedRmeOffE {ε α : Type} (yes no : SailME ε α) (h : ScopedE WalkOff no) :
    ScopedE WalkOff (do if ← liftM (HaveRME ()) then yes else no) := by
  refine scopedECongr (n := no) (fun s off => ?_) h
  simp only [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk, EStateM.bind,
    liftM, monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map, EStateM.map, rmeOffRun off,
    Bool.false_eq_true, ite_false]

theorem scopedTlbOffE {ε α : Type} (yes no : SailME ε α) (h : ScopedE WalkOff no) :
    ScopedE WalkOff
        (do if ← liftM (ArmFull.readReg Register.__tlb_enabled : SailM Bool) then yes else no) :=
      by
  refine scopedECongr (n := no) (fun s off => ?_) h
  simp only [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk, EStateM.bind,
    liftM, monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map, EStateM.map, tlbOffRun off,
    Bool.false_eq_true, ite_false]
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.Decode.CacheWalk
open IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false
set_option maxHeartbeats 450000

theorem checkedNewWalkDescriptor : Checked (NewAccDesc .AccessType_TTW) := by
  refine checkedNewDescriptorFromQueries _ C6WalkQueryLeaf.ArmFull.Functions.SecurityStateAtEL ?_
  change Checked (GenMPAMcurEL .AccessType_GPR)
  exact checkedCurrentMPAM _ C6WalkQueryLeaf.genMpamGpr

theorem checkedWalkAccessDescriptor (top : Bool) (range : VARange) (access : AccessDescriptor) :
    Checked (CreateAccDescS1TTW top range access) := by
  unfold CreateAccDescS1TTW
  exact checkedBind checkedNewWalkDescriptor (fun _ => pairedPure _)

theorem checkedUpdateAccessDescriptor (access : AccessDescriptor) :
    Checked (CreateAccDescTTEUpdate access) := by
  unfold CreateAccDescTTEUpdate
  exact checkedBind checkedNewWalkDescriptor (fun _ => pairedPure _)

theorem scopedWalkAccessDescriptor {ε : Type} (top : Bool) (range : VARange)
    (access : AccessDescriptor) :
    ScopedE WalkOff (liftM (CreateAccDescS1TTW top range access) : SailME ε AccessDescriptor) :=
  scopedLiftE (checkedToScoped (checkedWalkAccessDescriptor top range access))
    (fun h ran => h.keep (success_projection walkSnapshot _
      (S1WF.ArmFull.Functions.CreateAccDescS1TTW top range access) _ _ _ ran))

theorem scopedUpdateAccessDescriptor {ε : Type} (access : AccessDescriptor) :
    ScopedE WalkOff (liftM (CreateAccDescTTEUpdate access) : SailME ε AccessDescriptor) :=
  scopedLiftE (checkedToScoped (checkedUpdateAccessDescriptor access))
    (fun h ran => h.keep (success_projection walkSnapshot _
      (S1WF.ArmFull.Functions.CreateAccDescTTEUpdate access) _ _ _ ran))
end
