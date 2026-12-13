/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleMemCallDischarge
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleMemCallDischarge
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleMemCallPure
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleMemPrim
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleMemCallPure
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkTranslate
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkTranslate
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleExplicitV2
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleDataMem
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Translate
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Translate

/-!
# `IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischarge`: Discharging `MemCallPairSound`
    & `ProfileCallPairSound`

Discharges the restated paired-execution contracts for the release `Mem.Call` constructors
and release `ProfOp`s under `DataMemRelease`.
-/

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
namespace IsaWitness.Std.Leak.Rel2

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Kit.Closure

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

theorem bind_ok_elim {α β : Type} {x : SailM α} {k : α → SailM β} {s t : State} {b : β}
    (h : (x >>= k) s = .ok b t) : ∃ a u, x s = .ok a u ∧ k a u = .ok b t := by
  change EStateM.bind x k s = .ok b t at h
  cases ox : x s with
  | error e u => simp [EStateM.bind, ox] at h
  | ok a u => simp [EStateM.bind, ox] at h; exact ⟨a, u, rfl, h⟩

theorem pure_ok_elim {α : Type} {a v : α} {s t : State}
    (h : (Pure.pure a : SailM α) s = .ok v t) : v = a ∧ t = s := by
  simp only [Pure.pure, EStateM.pure] at h
  cases h; exact ⟨rfl, rfl⟩

/-! ## 1. `AArch64_Abort` never returns `.ok` -/

private structure NoOk {α : Type} (m : SailM α) : Prop where
  never : ∀ s a t, m s ≠ .ok a t

private theorem noOk_bind_r {α β : Type} {x : SailM α} {k : α → SailM β}
    (hk : ∀ a, NoOk (k a)) : NoOk (x >>= k) := ⟨fun s b t h => by
  obtain ⟨a, u, _, h2⟩ := bind_ok_elim h
  exact (hk a).never u b t h2⟩

private theorem noOk_ite {α : Type} (c : Prop) [Decidable c] {x y : SailM α}
    (hx : c → NoOk x) (hy : ¬ c → NoOk y) : NoOk (if c then x else y) := by
  split
  · next hc => exact hx hc
  · next hc => exact hy hc

macro "nook_step" : tactic => `(tactic| repeat'
  first
  | (intro x)
  | ev_beta
  | ev_jp
  | ev_hyp
  | (ev_head Bind.bind; refine noOk_bind_r fun _ => ?_)
  | (ev_head ite; refine noOk_ite _ (fun _ => ?_) (fun _ => ?_))
  | (ev_head ArmFull.Functions.AArch64_TakeException;
     exact ⟨IsaWitness.Std.UserView.Decode.takeException_noOk _ _ _ _⟩))

private theorem abort_noOk_struct (va : BitVec 64) (f : FaultRecord) : NoOk (AArch64_Abort va f) :=
  by
  unfold AArch64_Abort
  refine noOk_bind_r fun b => noOk_ite _ (fun _ => ?_) (fun _ => ?_)
  · refine noOk_ite _ (fun _ => ?_) (fun _ => ?_)
    · refine noOk_bind_r fun b2 => noOk_ite _ (fun _ => ?_) (fun _ => ?_)
      · unfold AArch64_VectorCatchException; nook_step
      · unfold AArch64_BreakpointException; nook_step
    · unfold AArch64_WatchpointException; nook_step
  · refine noOk_bind_r fun b2 => noOk_ite _ (fun _ => ?_) (fun _ => ?_)
    · unfold TakeGPCException; nook_step
    · refine noOk_ite _ (fun _ => ?_) (fun _ => ?_)
      · unfold AArch64_InstructionAbort; nook_step
      · unfold AArch64_DataAbort; nook_step

@[expose] public section

/-- `AArch64_Abort` always unwinds via `AArch64_TakeException` and never returns `.ok`. -/
theorem abort_noOk (va : BitVec 64) (f : FaultRecord) :
    ∀ s a t, AArch64_Abort va f s ≠ .ok a t :=
  (abort_noOk_struct va f).never

/-! ## 2. Release state predicate `DataMemRelease` (Rel2, decision 278) and `WalkLeakDetermined`

This is the repaired copy of `IsaWitness.Std.Leak.DataMemRelease`, which is unsatisfiable (lane-a2):
    its pure
sub-step fixed only registers and memory (so a reach could fabricate any event log), and its
    GIC/UART clauses
ranged over states with unrelated registers and over every EL0 descriptor. Here the pure sub-step
    also keeps the
event log, the GIC/UART clauses require `RegsNear` registers, and descriptors are EL0 release
    (`GPR`/`ASIMD`) ones. -/

/-- The release descriptors of `DataMemRelease` (Rel2): a `GPR` or `ASIMD` data access (V1's
`isReleaseAccType`), Non-secure and plain (the access fields of
    `Translate.InScope`). Every descriptor
`CreateAccDescGPR` / `CreateAccDescASIMD` / `CreateAccDescExLDST` build at an EL0 state with
    Non-secure
`security0` and TME off is one. -/
def isReleaseAccType (acc : AccessDescriptor) : Prop :=
  IsaWitness.Std.Leak.isReleaseAccType acc ∧ acc.ss = .SS_NonSecure ∧ acc.transactional = false ∧
  acc.nonfault = false ∧ acc.firstfault = false ∧ acc.ls64 = false ∧ acc.tagaccess = false ∧
      acc.a32lsmd = false

theorem isReleaseAccType.v1 {acc : AccessDescriptor} (h : isReleaseAccType acc) :
    IsaWitness.Std.Leak.isReleaseAccType acc := h.1

/-- The registers a release control clause may be applied at: those of the release state, or those
    with only the
exclusive monitor set (`setExclusive` sets it before its walk). -/
@[expose] def RegsNear (u s : State) : Prop :=
  u.regs = s.regs ∨ ∃ b, u.regs = Register.__ExclusiveMonitorSet.set b s.regs

/-- Single-state release controls for EL0 `Mem.Call` paired execution. -/
def DataMemCtrl (s : State) : Prop :=
  Register.__tlb_enabled.get s.regs = false ∧
  featureAt s.regs .FEAT_RME = false ∧
  IsaWitness.Std.Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧
  _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1 ∧
  _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1 ∧
  (Register.PSTATE.get s.regs).EL = EL0 ∧
  featureAt s.regs .FEAT_TME = false ∧
  featureAt s.regs .FEAT_MTE2 = false ∧
  featureAt s.regs .FEAT_MTE_STORE_ONLY = false ∧
  Register.SPESampleInFlight.get s.regs = false ∧
  (∀ (u : State) (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (size : Int)
      (ad : AddressDescriptor) (m : State),
      u.mem = s.mem → RegsNear u s → acc.el = EL0 → isReleaseAccType acc →
      AArch64_TranslateAddress va acc aligned size u = .ok ad m → IsFault ad = false →
      ∀ (off : Int), 0 ≤ off → off < 16 →
        (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb
                                          (BitVec.addInt ad.paddress.address off) 55 16) ==
          Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false) ∧
  (∀ (u : State) (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (size : Int)
      (ad : AddressDescriptor) (m : State),
      u.mem = s.mem → RegsNear u s → acc.el = EL0 → isReleaseAccType acc →
      AArch64_TranslateAddress va acc aligned size u = .ok ad m → IsFault ad = false →
      ∀ (off : Int), 0 ≤ off → off < 16 →
        (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb
                                          (BitVec.addInt ad.paddress.address off) 55 16) ==
          Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false) ∧
  (∀ (u : State) (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (size : Int)
      (ad : AddressDescriptor) (m : State),
      u.mem = s.mem → RegsNear u s → acc.el = EL0 → isReleaseAccType acc →
      AArch64_TranslateAddress va acc aligned size u = .ok ad m →
      ∀ e ∈ eventDelta u m, ∀ pa n v k tag, e = .memRead pa n v k tag → pa >>> 16 ≠
          GIC_BASE.toNat) ∧
  IsaWitness.Std.Mem.security0 s.regs = .SS_NonSecure ∧ IsaWitness.Std.Regime.noAArch32Above s.regs
      ∧
  featureAt s.regs .FEAT_AA64EL0 = true ∧ SecurityEncodingValid s.regs ∧ s.regs.PSTATE.nRW = 0#1

theorem DataMemCtrl.tlbOff {s} (h : DataMemCtrl s) : Register.__tlb_enabled.get s.regs = false :=
  h.1
theorem DataMemCtrl.rmeOff {s} (h : DataMemCtrl s) : featureAt s.regs .FEAT_RME = false := h.2.1
theorem DataMemCtrl.regimeEL20 {s} (h : DataMemCtrl s) :
    IsaWitness.Std.Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20 := h.2.2.1
theorem DataMemCtrl.mdeZero {s} (h : DataMemCtrl s) :
    _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1 := h.2.2.2.1
theorem DataMemCtrl.hdeZero {s} (h : DataMemCtrl s) :
    _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1 := h.2.2.2.2.1
theorem DataMemCtrl.atEL0 {s} (h : DataMemCtrl s) : (Register.PSTATE.get s.regs).EL = EL0 :=
  h.2.2.2.2.2.1
theorem DataMemCtrl.tmeOff {s} (h : DataMemCtrl s) : featureAt s.regs .FEAT_TME = false :=
  h.2.2.2.2.2.2.1
theorem DataMemCtrl.mte2Off {s} (h : DataMemCtrl s) : featureAt s.regs .FEAT_MTE2 = false :=
  h.2.2.2.2.2.2.2.1
theorem DataMemCtrl.mteStoreOnlyOff {s} (h : DataMemCtrl s) :
    featureAt s.regs .FEAT_MTE_STORE_ONLY = false := h.2.2.2.2.2.2.2.2.1
theorem DataMemCtrl.speNotInFlight {s} (h : DataMemCtrl s) :
    Register.SPESampleInFlight.get s.regs = false := h.2.2.2.2.2.2.2.2.2.1
theorem DataMemCtrl.noGicTrans {s} (h : DataMemCtrl s) :
    ∀ (u : State) (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (size : Int)
      (ad : AddressDescriptor) (m : State),
      u.mem = s.mem → RegsNear u s → acc.el = EL0 → isReleaseAccType acc →
      AArch64_TranslateAddress va acc aligned size u = .ok ad m → IsFault ad = false →
      ∀ (off : Int), 0 ≤ off → off < 16 →
        (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb
                                          (BitVec.addInt ad.paddress.address off) 55 16) ==
          Sail.BitVec.castWidth (m := 40)
              (ZeroExtend1 (m := 40) GIC_BASE)) = false := h.2.2.2.2.2.2.2.2.2.2.1
theorem DataMemCtrl.noUartTrans {s} (h : DataMemCtrl s) :
    ∀ (u : State) (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (size : Int)
      (ad : AddressDescriptor) (m : State),
      u.mem = s.mem → RegsNear u s → acc.el = EL0 → isReleaseAccType acc →
      AArch64_TranslateAddress va acc aligned size u = .ok ad m → IsFault ad = false →
      ∀ (off : Int), 0 ≤ off → off < 16 →
        (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb
                                          (BitVec.addInt ad.paddress.address off) 55 16) ==
          Sail.BitVec.castWidth (m := 40)
              (ZeroExtend1 (m := 40) UART_BASE)) = false := h.2.2.2.2.2.2.2.2.2.2.2.1
theorem DataMemCtrl.noGicWalk {s} (h : DataMemCtrl s) :
    ∀ (u : State) (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (size : Int)
      (ad : AddressDescriptor) (m : State),
      u.mem = s.mem → RegsNear u s → acc.el = EL0 → isReleaseAccType acc →
      AArch64_TranslateAddress va acc aligned size u = .ok ad m →
      ∀ e ∈ eventDelta u m, ∀ pa n v k tag, e = .memRead pa n v k tag → pa >>> 16 ≠ GIC_BASE.toNat
          :=
        h.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem DataMemCtrl.secNS {s} (h : DataMemCtrl s) : IsaWitness.Std.Mem.security0 s.regs =
    .SS_NonSecure :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem DataMemCtrl.noA32 {s} (h : DataMemCtrl s) : IsaWitness.Std.Regime.noAArch32Above s.regs :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem DataMemCtrl.aa64 {s} (h : DataMemCtrl s) : featureAt s.regs .FEAT_AA64EL0 = true :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem DataMemCtrl.secValid {s} (h : DataMemCtrl s) : SecurityEncodingValid s.regs :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem DataMemCtrl.nRW0 {s} (h : DataMemCtrl s) : s.regs.PSTATE.nRW = 0#1 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- The EL0 `GPR` descriptor of the kits is a release descriptor at a release-control state. -/
theorem accGPR0_release (memop : MemOp) (nt tc : Bool) (D : AccessDescriptor) {s : State}
    (h : DataMemCtrl s) :
    isReleaseAccType (IsaWitness.Std.Mem.accGPR0 memop nt false tc D s.regs) :=
  ⟨.inl rfl, h.secNS, by simp [IsaWitness.Std.Mem.accGPR0, IsaWitness.Std.Mem.accGPR,
                               IsaWitness.Std.Mem.tmeFlag, h.tmeOff],
   rfl, rfl, rfl, rfl, rfl⟩

/-- The EL0 `ASIMD` descriptor of the kits is a release descriptor at a release-control state. -/
theorem accASIMD0_release (memop : MemOp) (nt tc : Bool) (D : AccessDescriptor) {s : State}
    (h : DataMemCtrl s) :
    isReleaseAccType (IsaWitness.Std.Mem.accASIMD0 memop nt tc D s.regs) :=
  ⟨.inr rfl, h.secNS, by simp [IsaWitness.Std.Mem.accASIMD0, IsaWitness.Std.Mem.accASIMD,
                               IsaWitness.Std.Mem.accGPR,
     IsaWitness.Std.Mem.tmeFlag, h.tmeOff], rfl, rfl, rfl, rfl, rfl⟩

/-- One EL0 `MemSingle` (or pure regs/mem-preserving) sub-step inside a multi-single
    `Mem_read__2`/`Mem_set__2`. -/
def MemSingleStep (s t : State) : Prop :=
  (t.regs = s.regs ∧ t.mem = s.mem ∧ t.events = s.events) ∨
  (∃ (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (al ip : Bool) (v : BitVec (sz * 8)),
    acc.el = EL0 ∧ isReleaseAccType acc ∧ AArch64_MemSingle_read__1 va sz acc al ip s = .ok v t) ∨
  (∃ (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (al ip : Bool) (v : BitVec (sz * 8)),
    acc.el = EL0 ∧ isReleaseAccType acc ∧ AArch64_MemSingle_set__1 va sz acc al ip v s = .ok () t)

theorem MemSingleStep.pure_rm {s t : State} (hr : t.regs = s.regs) (hm : t.mem = s.mem)
    (he : t.events = s.events) : MemSingleStep s t := .inl ⟨hr, hm, he⟩

theorem MemSingleStep.read (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (al ip : Bool)
    (s t : State) (v : BitVec (sz * 8))
    (hel : acc.el = EL0) (hra : isReleaseAccType acc)
        (h : AArch64_MemSingle_read__1 va sz acc al ip s = .ok v t) :
    MemSingleStep s t := .inr (.inl ⟨va, sz, acc, al, ip, v, hel, hra, h⟩)

theorem MemSingleStep.write (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (al ip : Bool)
    (v : BitVec (sz * 8)) (s t : State)
    (hel : acc.el = EL0) (hra : isReleaseAccType acc)
        (h : AArch64_MemSingle_set__1 va sz acc al ip v s = .ok () t) :
    MemSingleStep s t := .inr (.inr ⟨va, sz, acc, al, ip, v, hel, hra, h⟩)

/-- Reflexive-transitive closure of `MemSingleStep`. -/
def MemSingleReach (s t : State) : Prop :=
  ∀ (P : State → State → Prop),
    (∀ u, P u u) →
    (∀ a b c, MemSingleStep a b → P b c → P a c) →
    P s t

theorem MemSingleReach.refl (s : State) : MemSingleReach s s :=
  fun _ hrefl _ => hrefl s

theorem MemSingleReach.step {s u t : State} (hs : MemSingleStep s u) (hr : MemSingleReach u t) :
    MemSingleReach s t :=
  fun P hrefl hstep => hstep s u t hs (hr P hrefl hstep)

theorem MemSingleReach.trans {s u t : State} (h1 : MemSingleReach s u) (h2 : MemSingleReach u t) :
    MemSingleReach s t :=
  h1 (fun a b => MemSingleReach b t → MemSingleReach a t) (fun _ h => h)
    (fun _ _ _ hs ih h => .step hs (ih h)) h2

/-- Release predicate for discharging EL0 `Mem.Call` paired execution (closed across multi-single
sub-steps, with EL0 data writes disjoint from page tables read by subsequent EL0 walks). -/
def DataMemRelease (s : State) : Prop :=
  (∀ u, MemSingleReach s u → DataMemCtrl u) ∧
  (∀ u1 u2 u3,
    MemSingleReach s u1 → MemSingleReach u1 u2 → MemSingleReach u2 u3 →
    ∀ pa ∈ contentWrittenBytes (eventDelta u1 u2),
      pa ∉ nonDataReadBytesV2 (eventDelta u2 u3))

theorem DataMemRelease.reachCtrl {s : State} (h : DataMemRelease s) :
    ∀ u, MemSingleReach s u → DataMemCtrl u := h.1
theorem DataMemRelease.noDataInLaterWalk {s : State} (h : DataMemRelease s) :
    ∀ u1 u2 u3,
      MemSingleReach s u1 → MemSingleReach u1 u2 → MemSingleReach u2 u3 →
      ∀ pa ∈ contentWrittenBytes (eventDelta u1 u2),
        pa ∉ nonDataReadBytesV2 (eventDelta u2 u3) := h.2

theorem DataMemRelease.ctrl {s : State} (h : DataMemRelease s) : DataMemCtrl s :=
  h.reachCtrl s (.refl s)

theorem DataMemRelease.afterReach {s t : State} (h : DataMemRelease s) (hr : MemSingleReach s t) :
    DataMemRelease t :=
  ⟨fun u hu => h.reachCtrl u (hr.trans hu),
   fun a b c ha hb hc => h.noDataInLaterWalk a b c (hr.trans ha) hb hc⟩


/-- `WalkLeakDetermined DataMemRelease` follows immediately from `walkLeak_of_releaseControls`. -/
theorem walkLeak_of_dataMemRelease : WalkLeakDetermined DataMemRelease :=
  walkLeak_of_releaseControls DataMemRelease (fun _ h => ⟨h.ctrl.regimeEL20, h.ctrl.mdeZero,
                                                          h.ctrl.hdeZero⟩)

end

private theorem walkLeak_of_tscope : WalkLeakDetermined TScope :=
  walkLeak_of_releaseControls TScope (fun _ h => ⟨h.2.1, h.2.2.1, h.2.2.2⟩)

theorem dataMemRelease_tscope {s : State} (h : DataMemRelease s) : TScope s :=
  ⟨⟨h.ctrl.tlbOff, h.ctrl.rmeOff⟩, h.ctrl.regimeEL20, h.ctrl.mdeZero, h.ctrl.hdeZero⟩

theorem tscope_of_regs_eq {s t : State} (hs : TScope s) (hr : t.regs = s.regs) : TScope t :=
  TScope.ofRegs hs (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr])
    (by rw [hr]) (by rw [hr]) (by rw [hr])

theorem tscope_of_setExcl {s : State} (hs : TScope s) :
    TScope { s with regs := Register.__ExclusiveMonitorSet.set true s.regs } :=
  TScope.ofRegs hs
    (by simp [Register.__tlb_enabled, Register.__ExclusiveMonitorSet, Regs.ref_Bool, RegMap.set])
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
    (by simp [Register.MDSCR_EL1, Register.__ExclusiveMonitorSet, Regs.ref_Bool])
    (by simp [Register._EDSCR, Register.__ExclusiveMonitorSet, Regs.ref_Bool])

private theorem contentWrittenBytes_memWrite_nonTtw (pa n : Nat) (va : Option Nat)
    (k : Access_kind arm_acc_type) (hk : ∀ u, k ≠ .AK_ttw u)
    (v : Option (BitVec (8 * n))) (tag : Option Bool) :
    contentWrittenBytes [.memWrite pa n va k v tag] = List.range' pa n := by
  cases k with
  | AK_ttw u => exact (hk u rfl).elim
  | _ => simp [contentWrittenBytes, writeBytes]

@[expose] public section

/-! ## 3. Non-GIC `PhysMemRead` and `PhysMemWrite` (RAM + UART, GPR + ASIMD) -/

/-- Paired `PhysMemRead` outside the GIC page (covers both RAM and UART, and both GPR and ASIMD). -/
theorem physMemRead_nonGic_pair (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (ti : Option TranslationInfo)
    (hG : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false)
    (D : Nat → Prop) (s1 s2 t1 t2 : State)
    (r1 r2 : PhysMemRetStatus × BitVec (8 * n))
    (hlow : LowEq D s1 s2)
    (h1 : PhysMemRead ad n acc ti s1 = .ok r1 t1)
    (h2 : PhysMemRead ad n acc ti s2 = .ok r2 t2) :
    r1.1 = CreatePhysMemRetStatus .Fault_None ∧
    r2.1 = CreatePhysMemRetStatus .Fault_None ∧
    EventsPrefix s1 t1 ∧ EventsPrefix s2 t2 ∧
      (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      LowEq D t1 t2 := by
  have hG' : ((n ≥b 4) &&
      (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address
        (Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1)) 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE))) = false := by
    have : Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1) = 55 := rfl
    rw [this, hG, Bool.and_false]
  by_cases hU :
      (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = true
  · have hU' : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address
        (Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1)) 16) ==
        Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = true := by
      have : Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1) = 55 := rfl
      rw [this, hU]
    have hPM : PhysMemRead ad n acc ti =
        pure (CreatePhysMemRetStatus Fault.Fault_None,
          BitVec.castWidth (__ReadUART (Sail.BitVec.extractLsb ad.paddress.address 15 0) n)) := by
      unfold PhysMemRead; dsimp only
      split
      · next hc => exact absurd (hG'.symm.trans hc) Bool.false_ne_true
      · split
        · rfl
        · next hc => exact absurd hU' hc
    rw [hPM] at h1 h2
    obtain ⟨rfl, rfl⟩ := pure_ok_elim h1
    obtain ⟨rfl, rfl⟩ := pure_ok_elim h2
    exact ⟨rfl, rfl, EventsPrefix.refl _, EventsPrefix.refl _, by simp [eventDelta], hlow⟩
  · have hU' : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address
        (Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1)) 16) ==
        Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false := by
      have : Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1) = 55 := rfl
      rw [this]; exact Bool.eq_false_iff.mpr hU
    have hPM : PhysMemRead ad n acc ti =
        (do
          let w__1 ← ConcurrencyInterfaceV1.sail_mem_read
            (read_request acc ti n ad.vaddress ad.paddress.address)
          pure (match w__1 with
            | Sail.Result.Ok (value, _) => (CreatePhysMemRetStatus Fault.Fault_None, value)
            | Sail.Result.Err statuscode =>
              (CreatePhysMemRetStatus statuscode,
                BitVec.castWidth (BitVec.zero (Int.toNatChecked (8 * ↑n)))))) := by
      unfold PhysMemRead; dsimp only
      split
      · next hc => exact absurd (hG'.symm.trans hc) Bool.false_ne_true
      · split
        · next hc => exact absurd (hU'.symm.trans hc) Bool.false_ne_true
        · rfl
    rw [hPM] at h1 h2
    obtain ⟨v1, u1, o1, h1'⟩ := bind_ok_elim h1
    obtain ⟨v2, u2, o2, h2'⟩ := bind_ok_elim h2
    obtain ⟨rfl, rfl⟩ := pure_ok_elim h1'
    obtain ⟨rfl, rfl⟩ := pure_ok_elim h2'
    obtain ⟨hp1, hp2, hd1, hd2, hev, hlow'⟩ :=
      explicit_sail_mem_read_pair _ D s1 s2 t1 t2 v1 v2 hlow o1 o2
    have hv1 : ∃ x, v1 = .Ok x := by
      change (PreSail.sail_mem_read _ : SailM _) s1 = .ok v1 t1 at o1
      rw [PreSail.sail_mem_read_eq] at o1
      simp only [Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, PreSail.logEvent_apply] at o1
      cases hb : (PreSail.readBytes n _ : SailM _) _ with
      | error e u => rw [hb] at o1; cases o1
      | ok val u => rw [hb] at o1; cases o1; exact ⟨val, rfl⟩
    have hv2 : ∃ x, v2 = .Ok x := by
      change (PreSail.sail_mem_read _ : SailM _) s2 = .ok v2 t2 at o2
      rw [PreSail.sail_mem_read_eq] at o2
      simp only [Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, PreSail.logEvent_apply] at o2
      cases hb : (PreSail.readBytes n _ : SailM _) _ with
      | error e u => rw [hb] at o2; cases o2
      | ok val u => rw [hb] at o2; cases o2; exact ⟨val, rfl⟩
    rcases hv1 with ⟨⟨_, _⟩, rfl⟩
    rcases hv2 with ⟨⟨_, _⟩, rfl⟩
    exact ⟨rfl, rfl, hp1, hp2, hev, hlow'⟩

/-- Paired `PhysMemWrite` outside the GIC page for any non-TTW access (covers both GPR and ASIMD,
and both RAM and UART). -/
theorem physMemWrite_nonGic_pair (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (ti : Option TranslationInfo) (v1 v2 : BitVec (8 * n))
    (hnonTtw : ∀ u,
     (write_request acc ti n ad.vaddress ad.paddress.address (Sail.BitVec.castWidth v1)).access_kind
         ≠ .AK_ttw u)
    (hG : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false)
    (D : Nat → Prop) (s1 s2 t1 t2 : State)
    (r1 r2 : PhysMemRetStatus)
    (hlow : LowEq D s1 s2)
    (h1 : PhysMemWrite ad n acc ti v1 s1 = .ok r1 t1)
    (h2 : PhysMemWrite ad n acc ti v2 s2 = .ok r2 t2) :
    r1 = CreatePhysMemRetStatus .Fault_None ∧
    r2 = CreatePhysMemRetStatus .Fault_None ∧
    EventsPrefix s1 t1 ∧ EventsPrefix s2 t2 ∧
      (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2 := by
  have hG' : ((n == 4) &&
      (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address
        (Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1)) 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE))) = false := by
    have : Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1) = 55 := rfl
    rw [this, hG, Bool.and_false]
  by_cases hU :
      (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = true
  · have hU' : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address
        (Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1)) 16) ==
        Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = true := by
      have : Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1) = 55 := rfl
      rw [this, hU]
    have hPM (v : BitVec (8 * n)) : PhysMemWrite ad n acc ti v =
        pure (CreatePhysMemRetStatus Fault.Fault_None) := by
      unfold PhysMemWrite; dsimp only
      split
      · next hc => exact absurd (hG'.symm.trans hc) Bool.false_ne_true
      · split
        · rfl
        · next hc => exact absurd hU' hc
    rw [hPM v1] at h1
    rw [hPM v2] at h2
    obtain ⟨rfl, rfl⟩ := pure_ok_elim h1
    obtain ⟨rfl, rfl⟩ := pure_ok_elim h2
    refine ⟨rfl, rfl, EventsPrefix.refl _, EventsPrefix.refl _, by simp [eventDelta], ?_⟩
    exact LowEq.mono (fun pa h => .inl h) hlow
  · have hU' : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address
        (Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1)) 16) ==
        Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false := by
      have : Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1) = 55 := rfl
      rw [this]; exact Bool.eq_false_iff.mpr hU
    have hPM (v : BitVec (8 * n)) : PhysMemWrite ad n acc ti v =
        (do
          let w__0 ← ConcurrencyInterfaceV1.sail_mem_write
            (write_request acc ti n ad.vaddress ad.paddress.address (Sail.BitVec.castWidth v))
          pure (match w__0 with
            | Sail.Result.Ok _ => CreatePhysMemRetStatus Fault.Fault_None
            | Sail.Result.Err statuscode => CreatePhysMemRetStatus statuscode)) := by
      unfold PhysMemWrite; dsimp only
      split
      · next hc => exact absurd (hG'.symm.trans hc) Bool.false_ne_true
      · split
        · next hc => exact absurd (hU'.symm.trans hc) Bool.false_ne_true
        · rfl
    rw [hPM v1] at h1
    rw [hPM v2] at h2
    obtain ⟨w1, u1, o1, h1'⟩ := bind_ok_elim h1
    obtain ⟨w2, u2, o2, h2'⟩ := bind_ok_elim h2
    obtain ⟨rfl, rfl⟩ := pure_ok_elim h1'
    obtain ⟨rfl, rfl⟩ := pure_ok_elim h2'
    let req1 := write_request acc ti n ad.vaddress ad.paddress.address (Sail.BitVec.castWidth v1)
    let req2 := write_request acc ti n ad.vaddress ad.paddress.address (Sail.BitVec.castWidth v2)
    have hr1 := Mem.Store.sailMemWrite_run req1 (Sail.BitVec.castWidth v1) rfl s1
    have hr2 := Mem.Store.sailMemWrite_run req2 (Sail.BitVec.castWidth v2) rfl s2
    have h1o : (PreSail.sail_mem_write req1 : SailM _) s1 = .ok w1 t1 := o1
    have h2o : (PreSail.sail_mem_write req2 : SailM _) s2 = .ok w2 t2 := o2
    rw [hr1] at h1o; rw [hr2] at h2o
    cases h1o; cases h2o
    let ev1 : Event :=
      .memWrite req1.pa.toNat n (req1.va.map (·.toNat)) req1.access_kind req1.value req1.tag
    let ev2 : Event :=
      .memWrite req2.pa.toNat n (req2.va.map (·.toNat)) req2.access_kind req2.value req2.tag
    have ha1 : ({ s1 with
        events := s1.events.push ev1,
        mem := (List.ofFn fun i : Fin n =>
                (req1.pa.toNat + i.val, (Sail.BitVec.castWidth v1 : BitVec (8 * n)).extractLsb'
                 (8 * i.val) 8)).foldl
          (fun m p => m.insert p.1 p.2) s1.mem } : State).events.toList = s1.events.toList ++ [ev1]
          := by simp
    have ha2 : ({ s2 with
        events := s2.events.push ev2,
        mem := (List.ofFn fun i : Fin n =>
                (req2.pa.toNat + i.val, (Sail.BitVec.castWidth v2 : BitVec (8 * n)).extractLsb'
                 (8 * i.val) 8)).foldl
          (fun m p => m.insert p.1 p.2) s2.mem } : State).events.toList = s2.events.toList ++ [ev2]
          := by simp
    have hd1 := eventDelta_of_append ha1
    have hd2 := eventDelta_of_append ha2
    refine ⟨rfl, rfl, EventsPrefix.of_append ha1, EventsPrefix.of_append ha2, ?_, ?_⟩
    · rw [hd1, hd2]; rfl
    · rw [hd1]; dsimp only [ev1]; rw [contentWrittenBytes_memWrite_nonTtw _ _ _ _ hnonTtw]
      refine ⟨hlow.regs, ?_, ?_⟩
      · intro pa hpa
        have hnotD : ¬ D pa := fun h => hpa (.inl h)
        have hnotW : pa ∉ List.range' req1.pa.toNat n := fun h => hpa (.inr h)
        change ((List.ofFn fun i : Fin n =>
                 (req1.pa.toNat + i.val, (Sail.BitVec.castWidth v1 : BitVec (8 * n)).extractLsb'
                  (8 * i.val) 8)).foldl
            (fun m p => m.insert p.1 p.2) s1.mem).get? pa =
          ((List.ofFn fun i : Fin n =>
            (req2.pa.toNat + i.val, (Sail.BitVec.castWidth v2 : BitVec (8 * n)).extractLsb'
             (8 * i.val) 8)).foldl
            (fun m p => m.insert p.1 p.2) s2.mem).get? pa
        rw [foldl_insert_get?_of_not_mem _ s1.mem pa (ofFn_writes_not_mem req1.pa.toNat pa _ hnotW)]
        rw [foldl_insert_get?_of_not_mem _ s2.mem pa (ofFn_writes_not_mem req2.pa.toNat pa _ hnotW)]
        exact hlow.mem pa hnotD
      · have hr := hlow.rest
        cases s1; cases s2; simp only at hr ⊢; cases hr; rfl

/-! ## 4. Paired `AArch64_SetExclusiveMonitors` and `AArch64_ExclusiveMonitorsPass` -/

private theorem createAccDescExLDST_gpr (memop : MemOp) (acqrel tagchecked : Bool)
    {s t : State} {acc : AccessDescriptor}
    (hel : (Register.PSTATE.get s.regs).EL = EL0)
    (h : CreateAccDescExLDST memop acqrel tagchecked s = .ok acc t) :
    acc.acctype = .AccessType_GPR := by
  unfold CreateAccDescExLDST at h
  simp only [Bind.bind, EStateM.bind, Pure.pure, EStateM.pure] at h
  cases o1 : NewAccDesc .AccessType_GPR s with
  | error e u => rw [o1] at h; cases h
  | ok a0 u1 =>
    rw [o1] at h; dsimp only at h
    have ha0 : a0.acctype = .AccessType_GPR := by
      unfold NewAccDesc at o1
      simp only [Bind.bind, EStateM.bind, Pure.pure, EStateM.pure] at o1
      cases ol : ArmFull.occLabel 769 s with
      | error e u => rw [ol] at o1; dsimp only at o1; cases o1
      | ok lbl u0a =>
        rw [ol] at o1; dsimp only at o1
        have hru0a : u0a.regs = s.regs := by
          have hl := (lqp_occLabel 769).ok (fun _ => False) s s u0a u0a lbl lbl
              (⟨UserContentRegsEq.refl s.regs, fun _ _ => rfl, rfl⟩) ol ol
          exact hl.2.2.2.1
        cases ou : undefined_AccessDescriptor lbl () u0a with
        | error e u => rw [ou] at o1; dsimp only at o1; cases o1
        | ok ad0 u0 =>
          rw [ou] at o1; dsimp only at o1
          have hru0 : u0.regs = s.regs := by
            have hl := (LQPLeaf.ArmFull.Functions.undefined_AccessDescriptor lbl ()).ok
              (fun _ => False) u0a u0a u0 u0 ad0 ad0 (⟨UserContentRegsEq.refl u0a.regs,
                                                       fun _ _ => rfl, rfl⟩) ou ou
            exact hl.2.2.2.1.trans hru0a
          simp only [ArmFull.readReg, PreSail.readReg, get, getThe, MonadStateOf.get,
            Bind.bind, EStateM.bind, EStateM.get, EStateM.pure, pure, hru0, hel] at o1
          cases os : SecurityStateAtEL EL0 u0 with
          | error e u => rw [os] at o1; dsimp only at o1; cases o1
          | ok ss u2 =>
            rw [os] at o1; dsimp only at o1
            cases om : GenMPAMcurEL .AccessType_GPR u2 with
            | error e u => rw [om] at o1; dsimp only at o1; cases o1
            | ok mp u3 =>
              rw [om] at o1; dsimp only at o1
              cases o1; rfl
    cases ot : HaveTME () u1 with
    | error e u => rw [ot] at h; cases h
    | ok b u2 =>
      rw [ot] at h; dsimp only at h
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases h; exact ha0
      | true =>
        simp only [↓reduceIte, ArmFull.readReg, PreSail.readReg, get, getThe, MonadStateOf.get,
          Bind.bind, EStateM.bind, EStateM.get, EStateM.pure, pure] at h
        cases h; exact ha0


theorem createAccDescExLDST_release (memop : MemOp) (acqrel tagchecked : Bool)
    {x t : State} {acc : AccessDescriptor}
    (h0 : x.regs.PSTATE.EL = EL0) (h32 : IsaWitness.Std.Regime.noAArch32Above x.regs)
    (h64 : featureAt x.regs .FEAT_AA64EL0 = true) (hv : SecurityEncodingValid x.regs)
        (hn : x.regs.PSTATE.nRW = 0#1)
    (hsec : IsaWitness.Std.Mem.security0 x.regs = .SS_NonSecure)
        (htme : featureAt x.regs .FEAT_TME = false)
    (h : CreateAccDescExLDST memop acqrel tagchecked x = .ok acc t) : isReleaseAccType acc := by
  rw [IsaWitness.Std.Mem.createAccDescExLDST_run memop acqrel tagchecked x h0 h32 h64 hv hn] at h
  cases h
  exact ⟨.inl rfl, hsec, by simp [IsaWitness.Std.Mem.accExLDST0,
                                  IsaWitness.Std.Mem.newAccDescGPR0, IsaWitness.Std.Mem.tmeFlag,
                                      htme],
    rfl, rfl, rfl, rfl, rfl⟩

/-- Paired soundness for `AArch64_SetExclusiveMonitors` under `DataMemRelease`. -/
theorem setExclusive_pair
    (va : BitVec 64) (sz : Int) (D : Nat → Prop) (s1 s2 t1 t2 : State)
    (hrel : DataMemRelease s1) (hlow : LowEq D s1 s2)
    (h1 : AArch64_SetExclusiveMonitors va sz s1 = .ok () t1)
    (h2 : AArch64_SetExclusiveMonitors va sz s2 = .ok () t2)
    (hpub : ∀ pa ∈ nonDataReadBytesV2 (eventDelta s1 t1), ¬ D pa) :
    EventsPrefix s1 t1 ∧ EventsPrefix s2 t2 ∧
      (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2 := by
  unfold AArch64_SetExclusiveMonitors at h1 h2
  obtain ⟨_, s1a, h1a, h1⟩ := bind_ok_elim h1
  obtain ⟨_, s2a, h2a, h2⟩ := bind_ok_elim h2
  have hs1a : s1a = { s1 with regs := Register.__ExclusiveMonitorSet.set true s1.regs } := by
    simp only [ArmFull.writeReg, PreSail.writeReg, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet] at h1a
    cases h1a; rfl
  have hs2a : s2a = { s2 with regs := Register.__ExclusiveMonitorSet.set true s2.regs } := by
    simp only [ArmFull.writeReg, PreSail.writeReg, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet] at h2a
    cases h2a; rfl
  subst hs1a hs2a
  have hlow_a : LowEq D { s1 with regs := Register.__ExclusiveMonitorSet.set true s1.regs }
      { s2 with regs := Register.__ExclusiveMonitorSet.set true s2.regs } := by
    refine ⟨?_, hlow.mem, ?_⟩
    · have eq := congrArg (Register.__ExclusiveMonitorSet.set true) hlow.regs
      simpa [UserContentRegsEq, userContentOf, Register.__ExclusiveMonitorSet,
             Regs.ref_Bool] using eq
    · have hr := hlow.rest
      cases s1; cases s2; simp only at hr ⊢; cases hr; rfl
  have hts_a : TScope { s1 with regs := Register.__ExclusiveMonitorSet.set true s1.regs } :=
    tscope_of_setExcl (dataMemRelease_tscope hrel)
  obtain ⟨acc1, s1b, oc1, h1⟩ := bind_ok_elim h1
  obtain ⟨acc2, s2b, oc2, h2⟩ := bind_ok_elim h2
  obtain ⟨rfl, he1b, he2b, hr1b, hr2b, hm1b, hm2b, hlow_b⟩ :=
    (LQPLeaf.ArmFull.Functions.CreateAccDescExLDST .MemOp_LOAD false false).ok D _ _ s1b s2b acc1
        acc2 hlow_a oc1 oc2
  have hacc_el : acc1.el = EL0 := createAccDescExLDST_el0 .MemOp_LOAD false false
      (s := { s1 with regs := Register.__ExclusiveMonitorSet.set true s1.regs })
          (show (Register.PSTATE.get _).EL = EL0 from hrel.ctrl.atEL0) oc1
  have hts_b : TScope s1b := tscope_of_regs_eq hts_a hr1b
  obtain ⟨ua1, s1c, ou1, h1⟩ := bind_ok_elim h1
  obtain ⟨ua2, s2c, ou2, h2⟩ := bind_ok_elim h2
  have hu_lqp : LowEqPureAction
      (if !IsAligned__1 va sz then AArch64_UnalignedAccessFaults acc1 va sz else pure false) :=
    lqp_ite _ (fun _ => LQPLeaf.ArmFull.Functions.AArch64_UnalignedAccessFaults acc1 va sz) (fun _ => lqp_pure false)
  obtain ⟨rfl, he1c, he2c, hr1c, hr2c, hm1c, hm2c, hlow_c⟩ :=
    hu_lqp.ok D s1b s2b s1c s2c ua1 ua2 hlow_b ou1 ou2
  have hts_c : TScope s1c := tscope_of_regs_eq hts_b hr1c
  cases ua1 with
  | true =>
    simp only [↓reduceIte] at h1
    obtain ⟨_, _, hab1, _⟩ := bind_ok_elim h1
    obtain ⟨f, u, _, hab2⟩ := bind_ok_elim hab1
    exact absurd hab2 (abort_noOk va f u () _)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
    obtain ⟨ad1, s1d, ot1, h1⟩ := bind_ok_elim h1
    obtain ⟨ad2, s2d, ot2, h2⟩ := bind_ok_elim h2
    obtain ⟨_, rfl⟩ := pure_ok_elim h1
    obtain ⟨_, rfl⟩ := pure_ok_elim h2
    have he1_eq : s1c.events = s1.events := he1c.trans he1b
    have he2_eq : s2c.events = s2.events := he2c.trans he2b
    have hdelta1 : eventDelta s1 t1 = eventDelta s1c t1 := by simp [eventDelta, he1_eq]
    have hdelta2 : eventDelta s2 t2 = eventDelta s2c t2 := by simp [eventDelta, he2_eq]
    have hm1c_eq : s1c.mem = s1.mem := hm1c.trans hm1b
    have ⟨_, hng1⟩ := translateAddress_nonGicNonExplicit va acc1 (IsAligned__1 va sz) sz
      hacc_el s1c t1 ad1 hts_c.1.1 hts_c.1.2 hts_c.2.1 hts_c.2.2.1 hts_c.2.2.2 ot1
    have hnon1 := (nonGicNonExplicit_to_dataVATraceV2_nil hng1
      (hrel.ctrl.noGicWalk s1c va acc1 (IsAligned__1 va sz) sz ad1 t1 hm1c_eq (by first
          | exact .inl (hr1c.trans hr1b)
          | exact .inr ⟨true, hr1c.trans hr1b⟩
          | exact .inr ⟨false, hr1c.trans hr1b⟩) hacc_el (createAccDescExLDST_release .MemOp_LOAD
                false false
                    (x := { s1 with regs := Register.__ExclusiveMonitorSet.set true s1.regs })
                        hrel.ctrl.atEL0 hrel.ctrl.noA32 hrel.ctrl.aa64 hrel.ctrl.secValid
                            hrel.ctrl.nRW0 hrel.ctrl.secNS hrel.ctrl.tmeOff oc1) ot1)).1
    have hwalkPub : ∀ pa ∈ (eventDelta s1c t1).flatMap readBytes, ¬ D pa := by
      intro pa hpa
      apply hpub pa
      rw [hdelta1]
      exact readBytes_subset_nonDataReadBytesV2 hnon1 pa hpa
    obtain ⟨_, hp1, hp2, hev, hlow_d⟩ :=
      translateAddress_lowEq_pair walkLeak_of_tscope D s1c s2c t1 t2 va acc1
        (IsAligned__1 va sz) sz ad1 ad2 hts_c hts_c.1.1 hts_c.1.2 hacc_el hlow_c ot1 ot2 hwalkPub
    refine ⟨(EventsPrefix.of_eq he1_eq).trans hp1, (EventsPrefix.of_eq he2_eq).trans hp2,
      ?_, LowEq.mono (fun pa h => .inl h) hlow_d⟩
    rw [hdelta1, hdelta2, hev]

/-- Paired soundness for `AArch64_ExclusiveMonitorsPass` under `DataMemRelease`
(also proves equal boolean return value `v1 = v2`!). -/
theorem exclusivePass_pair
    (va : BitVec 64) (sz : Int) (D : Nat → Prop) (s1 s2 t1 t2 : State) (v1 v2 : Bool)
    (hrel : DataMemRelease s1) (hlow : LowEq D s1 s2)
    (h1 : AArch64_ExclusiveMonitorsPass va sz s1 = .ok v1 t1)
    (h2 : AArch64_ExclusiveMonitorsPass va sz s2 = .ok v2 t2)
    (hpub : ∀ pa ∈ nonDataReadBytesV2 (eventDelta s1 t1), ¬ D pa) :
    v1 = v2 ∧ EventsPrefix s1 t1 ∧ EventsPrefix s2 t2 ∧
      (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2 := by
  unfold AArch64_ExclusiveMonitorsPass at h1 h2
  have hts_a : TScope s1 := dataMemRelease_tscope hrel
  obtain ⟨acc1, s1b, oc1, h1⟩ := bind_ok_elim h1
  obtain ⟨acc2, s2b, oc2, h2⟩ := bind_ok_elim h2
  obtain ⟨rfl, he1b, he2b, hr1b, hr2b, hm1b, hm2b, hlow_b⟩ :=
    (LQPLeaf.ArmFull.Functions.CreateAccDescExLDST .MemOp_STORE false false).ok D s1 s2 s1b s2b acc1
        acc2 hlow oc1 oc2
  have hacc_el : acc1.el = EL0 :=
    createAccDescExLDST_el0 .MemOp_STORE false false hrel.ctrl.atEL0 oc1
  have hts_b : TScope s1b := tscope_of_regs_eq hts_a hr1b
  obtain ⟨ua1, s1c, ou1, h1⟩ := bind_ok_elim h1
  obtain ⟨ua2, s2c, ou2, h2⟩ := bind_ok_elim h2
  have hu_lqp : LowEqPureAction
      (if !IsAligned__1 va sz then AArch64_UnalignedAccessFaults acc1 va sz else pure false) :=
    lqp_ite _ (fun _ => LQPLeaf.ArmFull.Functions.AArch64_UnalignedAccessFaults acc1 va sz) (fun _ => lqp_pure false)
  obtain ⟨rfl, he1c, he2c, hr1c, hr2c, hm1c, hm2c, hlow_c⟩ :=
    hu_lqp.ok D s1b s2b s1c s2c ua1 ua2 hlow_b ou1 ou2
  have hts_c : TScope s1c := tscope_of_regs_eq hts_b hr1c
  cases ua1 with
  | true =>
    simp only [↓reduceIte] at h1
    obtain ⟨_, _, hab1, _⟩ := bind_ok_elim h1
    obtain ⟨f, u, _, hab2⟩ := bind_ok_elim hab1
    exact absurd hab2 (abort_noOk va f u () _)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
    split at h1
    · next hnot =>
      simp only [hnot] at h2
      obtain ⟨rfl, rfl⟩ := pure_ok_elim h1
      obtain ⟨rfl, rfl⟩ := pure_ok_elim h2
      have he1_eq : t1.events = s1.events := he1c.trans he1b
      have he2_eq : t2.events = s2.events := he2c.trans he2b
      refine ⟨rfl, EventsPrefix.of_eq he1_eq, EventsPrefix.of_eq he2_eq,
        by simp [eventDelta, he1_eq, he2_eq], LowEq.mono (fun pa h => .inl h) hlow_c⟩
    · next hnot =>
      simp only [hnot] at h2
      obtain ⟨ad1, s1d, ot1, h1⟩ := bind_ok_elim h1
      obtain ⟨ad2, s2d, ot2, h2⟩ := bind_ok_elim h2
      cases hf : IsFault ad1 with
      | true =>
        simp only [hf, ↓reduceIte] at h1
        obtain ⟨_, _, hab, _⟩ := bind_ok_elim h1
        exact absurd hab (abort_noOk va ad1.fault s1d () _)
      | false =>
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at h1
        have htail_lqp (ad : AddressDescriptor) :
            LowEqPureAction (do
              let passed ← IsExclusiveLocal ad.paddress (ProcessorID ()) sz
              if passed && (ad.memattrs.shareability != Shareability.Shareability_NSH) then
                IsExclusiveGlobal ad.paddress (ProcessorID ()) sz
              else pure passed) :=
          lqp_bind (LQPLeaf.ArmFull.Functions.IsExclusiveLocal ad.paddress (ProcessorID ()) sz) fun passed =>
            lqp_ite _ (fun _ => LQPLeaf.ArmFull.Functions.IsExclusiveGlobal ad.paddress
                       (ProcessorID ()) sz)
              (fun _ => lqp_pure passed)
        have he1_tail : t1.events = s1d.events := by
          have hl := (htail_lqp ad1).ok D s1d s1d t1 t1 v1 v1
            ⟨UserContentRegsEq.refl s1d.regs, fun _ _ => rfl, rfl⟩ h1 h1
          exact hl.2.1
        have he1_pre : s1c.events = s1.events := he1c.trans he1b
        have he2_pre : s2c.events = s2.events := he2c.trans he2b
        have hdelta1 : eventDelta s1 t1 = eventDelta s1c s1d := by
          simp [eventDelta, he1_pre, he1_tail]
        have ⟨_, hng1⟩ := translateAddress_nonGicNonExplicit va acc1 (IsAligned__1 va sz) sz
          hacc_el s1c s1d ad1 hts_c.1.1 hts_c.1.2 hts_c.2.1 hts_c.2.2.1 hts_c.2.2.2 ot1
        have hm1c_eq : s1c.mem = s1.mem := hm1c.trans hm1b
        have hnon1 := (nonGicNonExplicit_to_dataVATraceV2_nil hng1
          (hrel.ctrl.noGicWalk s1c va acc1 (IsAligned__1 va sz) sz ad1 s1d hm1c_eq (by first
              | exact .inl (hr1c.trans hr1b)
              | exact .inr ⟨true, hr1c.trans hr1b⟩
              | exact .inr ⟨false, hr1c.trans hr1b⟩) hacc_el (createAccDescExLDST_release _ _ _
                    hrel.ctrl.atEL0 hrel.ctrl.noA32 hrel.ctrl.aa64 hrel.ctrl.secValid hrel.ctrl.nRW0
                        hrel.ctrl.secNS hrel.ctrl.tmeOff oc1) ot1)).1
        have hwalkPub : ∀ pa ∈ (eventDelta s1c s1d).flatMap readBytes, ¬ D pa := by
          intro pa hpa
          apply hpub pa
          rw [hdelta1]
          exact readBytes_subset_nonDataReadBytesV2 hnon1 pa hpa
        obtain ⟨rfl, hp1, hp2, hev, hlow_d⟩ :=
          translateAddress_lowEq_pair walkLeak_of_tscope D s1c s2c s1d s2d va acc1
            (IsAligned__1 va sz) sz ad1 ad2 hts_c hts_c.1.1 hts_c.1.2 hacc_el hlow_c ot1 ot2
                hwalkPub
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at h2
        obtain ⟨rfl, _, he2_tail, _, _, _, _, hlow_e⟩ :=
          (htail_lqp ad1).ok D s1d s2d t1 t2 v1 v2 hlow_d h1 h2
        have hdelta2 : eventDelta s2 t2 = eventDelta s2c s2d := by
          simp [eventDelta, he2_pre, he2_tail]
        refine ⟨rfl, (EventsPrefix.of_eq he1_pre).trans (hp1.trans (EventsPrefix.of_eq he1_tail)),
          (EventsPrefix.of_eq he2_pre).trans (hp2.trans (EventsPrefix.of_eq he2_tail)),
          ?_, LowEq.mono (fun pa h => .inl h) hlow_e⟩
        rw [hdelta1, hdelta2, hev]


/-! ## 5. Post-walk paired execution (`PostWalkPair`) -/

end

theorem eventDelta_concat {s u t : State} (h1 : EventsPrefix s u) (h2 : EventsPrefix u t) :
    eventDelta s t = eventDelta s u ++ eventDelta u t :=
  EventsPrefix.eventDelta_append h1 h2

private theorem isReleaseAccType_nonTtw {acc : AccessDescriptor} (h : isReleaseAccType acc)
    (ti : Option TranslationInfo) (n : Nat) (va : BitVec 64) (pa : BitVec 56) (v : BitVec (8 * n)) :
    ∀ u, (write_request acc ti n va pa v).access_kind ≠ .AK_ttw u := by
  intro u
  rcases h.1 with h | h <;>
    simp [write_request, AccessDescriptor_to_Access_kind, h]

theorem isReleaseAccType_write_dataVATraceV2 {acc : AccessDescriptor} (h : isReleaseAccType acc)
    (ti : Option TranslationInfo) (n : Nat) (va : BitVec 64) (pa : BitVec 56) (v : BitVec (8 * n)) :
    (dataVATraceV2 [.memWrite (write_request acc ti n va pa v).pa.toNat n
      ((write_request acc ti n va pa v).va.map (·.toNat))
      (write_request acc ti n va pa v).access_kind
      (write_request acc ti n va pa v).value
      (write_request acc ti n va pa v).tag]).length = 1 := by
  rcases h.1 with h | h <;>
    simp [write_request, AccessDescriptor_to_Access_kind, h, dataVATraceV2, isExplicitV2]

private theorem dataVATraceV2_eraseValue (ev : Event) :
    (match eraseValue ev with
     | .memRead _ n va k _ => if isExplicitV2 k then some (va, n, false) else none
     | .memWrite _ n va k _ _ => if isExplicitV2 k then some (va, n, true) else none
     | _ => none) =
    (match ev with
     | .memRead _ n va k _ => if isExplicitV2 k then some (va, n, false) else none
     | .memWrite _ n va k _ _ => if isExplicitV2 k then some (va, n, true) else none
     | _ => none) := by
  cases ev <;> rfl

private theorem dataVATraceV2_map_eraseValue (es : List Event) :
    dataVATraceV2 (es.map eraseValue) = dataVATraceV2 es := by
  unfold dataVATraceV2
  rw [List.filterMap_map]
  congr 1; funext ev; exact dataVATraceV2_eraseValue ev

private theorem dataVATraceV2_eq_of_eraseValue_eq {es1 es2 : List Event}
    (h : es1.map eraseValue = es2.map eraseValue) :
    dataVATraceV2 es1 = dataVATraceV2 es2 := by
  rw [← dataVATraceV2_map_eraseValue es1, ← dataVATraceV2_map_eraseValue es2, h]

theorem bv_addInt_zero {w : Nat} (x : BitVec w) : BitVec.addInt x 0 = x := by
  simp [BitVec.addInt]

theorem bv_addInt_addInt {w : Nat} (x : BitVec w) (a b : Int) :
    BitVec.addInt (BitVec.addInt x a) b = BitVec.addInt x (a + b) := by
  simp [BitVec.addInt, BitVec.ofInt_add, BitVec.add_assoc]

theorem isFault2_none : IsFault__2 (CreatePhysMemRetStatus .Fault_None) = false := by
  decide

theorem haveTME_false {s t : State} {b : Bool}
    (ht : featureAt s.regs .FEAT_TME = false)
    (h : HaveTME () s = .ok b t) : b = false ∧ t = s := by
  unfold HaveTME IsFeatureImplemented at h
  unfold featureAt at ht
  simp only [ArmFull.readReg, PreSail.readReg, get, getThe, MonadStateOf.get,
    Bind.bind, EStateM.bind, EStateM.get, EStateM.pure, pure] at h
  change EStateM.Result.ok (s.regs.FeatureImpl[Sail.Int.toNatChecked (num_of_Feature .FEAT_TME)]!) s
      = .ok b t at h
  rw [ht] at h; cases h; exact ⟨rfl, rfl⟩

theorem haveMTE2Ext_false {s t : State} {b : Bool}
    (ht : featureAt s.regs .FEAT_MTE2 = false)
    (h : HaveMTE2Ext () s = .ok b t) : b = false ∧ t = s := by
  unfold HaveMTE2Ext IsFeatureImplemented at h
  unfold featureAt at ht
  simp only [ArmFull.readReg, PreSail.readReg, get, getThe, MonadStateOf.get,
    Bind.bind, EStateM.bind, EStateM.get, EStateM.pure, pure] at h
  change EStateM.Result.ok (s.regs.FeatureImpl[Sail.Int.toNatChecked (num_of_Feature .FEAT_MTE2)]!)
      s = .ok b t at h
  rw [ht] at h; cases h; exact ⟨rfl, rfl⟩

theorem haveMTEStoreOnlyExt_false {s t : State} {b : Bool}
    (ht : featureAt s.regs .FEAT_MTE_STORE_ONLY = false)
    (h : HaveMTEStoreOnlyExt () s = .ok b t) : b = false ∧ t = s := by
  unfold HaveMTEStoreOnlyExt IsFeatureImplemented at h
  unfold featureAt at ht
  simp only [ArmFull.readReg, PreSail.readReg, get, getThe, MonadStateOf.get,
    Bind.bind, EStateM.bind, EStateM.get, EStateM.pure, pure] at h
  change EStateM.Result.ok
      (s.regs.FeatureImpl[Sail.Int.toNatChecked (num_of_Feature .FEAT_MTE_STORE_ONLY)]!) s = .ok b t
          at h
  rw [ht] at h; cases h; exact ⟨rfl, rfl⟩

theorem readReg_speInFlight_false {s t : State} {b : Bool}
    (hs : Register.SPESampleInFlight.get s.regs = false)
    (h : (ArmFull.readReg Register.SPESampleInFlight : SailM Bool) s = .ok b t) :
    b = false ∧ t = s := by
  simp only [ArmFull.readReg, PreSail.readReg, get, getThe, MonadStateOf.get,
    Bind.bind, EStateM.bind, EStateM.get, EStateM.pure, pure] at h
  rw [hs] at h; cases h; exact ⟨rfl, rfl⟩

private theorem lqp_undefined_Fault (l : ChoiceLabel) :
    LowEqPureAction (undefined_Fault l ()) := by
  unfold undefined_Fault
  exact lqp_internal_pick_at (l.child 0) _

private theorem lqp_undefined_ErrorState (l : ChoiceLabel) :
    LowEqPureAction (undefined_ErrorState l ()) := by
  unfold undefined_ErrorState
  exact lqp_internal_pick_at (l.child 0) _

theorem lqp_undefined_PhysMemRetStatus (l : ChoiceLabel) :
    LowEqPureAction (undefined_PhysMemRetStatus l ()) := by
  unfold undefined_PhysMemRetStatus
  exact lqp_bind (lqp_undefined_Fault _) fun _ =>
    lqp_bind (lqp_choose_bv _ _) fun _ =>
    lqp_bind (lqp_undefined_ErrorState _) fun _ =>
    lqp_bind (lqp_choose_bv _ _) fun _ => lqp_pure _

theorem lqp_undefined_Constraint (l : ChoiceLabel) :
    LowEqPureAction (undefined_Constraint l ()) := by
  unfold undefined_Constraint
  exact lqp_internal_pick_at (l.child 0) _

theorem lqp_constrainUnpredictable_devpage2 :
    LowEqPureAction (ConstrainUnpredictable .Unpredictable_DEVPAGE2) := by
  unfold ConstrainUnpredictable C47PickDEVPAGE2
  exact lqp_bind (lqp_bind (lqp_occLabel 1195) fun l => lqp_map _ (lqp_choose_range l 0 1))
    fun _ => lqp_pure _

/-- Paired post-walk execution contract: no walk/TTW reads, only pure helpers + non-GIC
    `PhysMemRead`
and non-GIC non-TTW `PhysMemWrite`. Composes cleanly across `bind`, `ite`, and `IntRange.forIn`. -/
private structure PostWalkPair {α : Type} (m1 m2 : SailM α) : Prop where
  ok : ∀ (D : Nat → Prop) (s1 s2 t1 t2 : State) (v1 v2 : α),
    LowEq D s1 s2 →
    m1 s1 = .ok v1 t1 →
    m2 s2 = .ok v2 t2 →
    EventsPrefix s1 t1 ∧ EventsPrefix s2 t2 ∧
      (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2

private theorem pwp_pure {α : Type} (a1 a2 : α) :
    PostWalkPair (Pure.pure a1 : SailM α) (Pure.pure a2 : SailM α) :=
  ⟨fun _ _ _ _ _ _ _ hlow h1 h2 => by
    obtain ⟨rfl, rfl⟩ := pure_ok_elim h1
    obtain ⟨rfl, rfl⟩ := pure_ok_elim h2
    exact ⟨EventsPrefix.refl _, EventsPrefix.refl _, by simp [eventDelta],
      LowEq.mono (fun _ h => .inl h) hlow⟩⟩

private theorem pwp_bind_any {α β : Type} {x1 x2 : SailM α} {k1 k2 : α → SailM β}
    (hx : PostWalkPair x1 x2) (hk : ∀ a1 a2, PostWalkPair (k1 a1) (k2 a2)) :
    PostWalkPair (x1 >>= k1) (x2 >>= k2) :=
  ⟨fun D s1 s2 t1 t2 b1 b2 hlow h1 h2 => by
    obtain ⟨a1, u1, ox1, ok1⟩ := bind_ok_elim h1
    obtain ⟨a2, u2, ox2, ok2⟩ := bind_ok_elim h2
    obtain ⟨hp1a, hp2a, heva, hlowa⟩ := hx.ok D s1 s2 u1 u2 a1 a2 hlow ox1 ox2
    obtain ⟨hp1b, hp2b, hevb, hlowb⟩ :=
      (hk a1 a2).ok (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 u1))
        u1 u2 t1 t2 b1 b2 hlowa ok1 ok2
    refine ⟨hp1a.trans hp1b, hp2a.trans hp2b, ?_, ?_⟩
    · rw [eventDelta_concat hp1a hp1b, eventDelta_concat hp2a hp2b,
          List.map_append, List.map_append, heva, hevb]
    · refine LowEq.mono (fun pa h => ?_) hlowb
      rw [eventDelta_concat hp1a hp1b, contentWrittenBytes_append]
      rcases h with (hD | hW1) | hW2
      · exact .inl hD
      · exact .inr (List.mem_append_left _ hW1)
      · exact .inr (List.mem_append_right _ hW2)⟩

private theorem pwp_bind_lqp {α β : Type} {x : SailM α} {k1 k2 : α → SailM β}
    (hx : LowEqPureAction x) (hk : ∀ a, PostWalkPair (k1 a) (k2 a)) :
    PostWalkPair (x >>= k1) (x >>= k2) :=
  ⟨fun D s1 s2 t1 t2 b1 b2 hlow h1 h2 => by
    obtain ⟨a1, u1, ox1, ok1⟩ := bind_ok_elim h1
    obtain ⟨a2, u2, ox2, ok2⟩ := bind_ok_elim h2
    obtain ⟨rfl, he1, he2, _, _, _, _, hlowa⟩ := hx.ok D s1 s2 u1 u2 a1 a2 hlow ox1 ox2
    obtain ⟨hp1b, hp2b, hevb, hlowb⟩ := (hk a1).ok D u1 u2 t1 t2 b1 b2 hlowa ok1 ok2
    have hd1 : eventDelta s1 t1 = eventDelta u1 t1 := by simp [eventDelta, he1]
    have hd2 : eventDelta s2 t2 = eventDelta u2 t2 := by simp [eventDelta, he2]
    refine ⟨(EventsPrefix.of_eq he1).trans hp1b, (EventsPrefix.of_eq he2).trans hp2b, ?_, ?_⟩
    · rw [hd1, hd2, hevb]
    · rw [hd1]; exact hlowb⟩

private theorem pwp_physMemRead_checked (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (hG : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false)
    {β : Type} (k1 k2 : BitVec (8 * n) → SailM β)
    (hk : ∀ v1 v2, PostWalkPair (k1 v1) (k2 v2)) :
    PostWalkPair
      (do
        let w ← (fun (x0, x1) => (x0, (Sail.BitVec.castWidth x1))) <$> PhysMemRead ad n acc none
        if IsFault__2 w.1 then HandleExternalReadAbort w.1 ad n acc else pure ()
        k1 w.2)
      (do
        let w ← (fun (x0, x1) => (x0, (Sail.BitVec.castWidth x1))) <$> PhysMemRead ad n acc none
        if IsFault__2 w.1 then HandleExternalReadAbort w.1 ad n acc else pure ()
        k2 w.2) :=
  ⟨fun D s1 s2 t1 t2 b1 b2 hlow h1 h2 => by
    obtain ⟨w1, u1, om1, ok1⟩ := bind_ok_elim h1
    obtain ⟨w2, u2, om2, ok2⟩ := bind_ok_elim h2
    simp only [Functor.map, EStateM.map] at om1 om2
    cases or1 : PhysMemRead ad n acc none s1 with
    | error e u => rw [or1] at om1; cases om1
    | ok r1 u1 =>
      cases or2 : PhysMemRead ad n acc none s2 with
      | error e u => rw [or2] at om2; cases om2
      | ok r2 u2 =>
        rw [or1] at om1; rw [or2] at om2
        cases om1; cases om2
        obtain ⟨hf1, hf2, hp1a, hp2a, heva, hlowa⟩ :=
          physMemRead_nonGic_pair ad n acc none hG D s1 s2 u1 u2 r1 r2 hlow or1 or2
        dsimp only at ok1 ok2
        rw [hf1, isFault2_none] at ok1
        rw [hf2, isFault2_none] at ok2
        simp only [Bool.false_eq_true, ↓reduceIte] at ok1 ok2
        obtain ⟨hp1b, hp2b, hevb, hlowb⟩ :=
          (hk (Sail.BitVec.castWidth r1.2) (Sail.BitVec.castWidth r2.2)).ok
            D u1 u2 t1 t2 b1 b2 hlowa ok1 ok2
        refine ⟨hp1a.trans hp1b, hp2a.trans hp2b, ?_, ?_⟩
        · rw [eventDelta_concat hp1a hp1b, eventDelta_concat hp2a hp2b,
              List.map_append, List.map_append, heva, hevb]
        · refine LowEq.mono (fun pa h => ?_) hlowb
          rw [eventDelta_concat hp1a hp1b, contentWrittenBytes_append]
          rcases h with hD | hW
          · exact .inl hD
          · exact .inr (List.mem_append_right _ hW)⟩

private theorem pwp_physMemWrite_checked (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (v1 v2 : BitVec (8 * n))
    (hG : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false)
    (hrelAcc : isReleaseAccType acc)
    {β : Type} (k1 k2 : SailM β)
    (hk : PostWalkPair k1 k2) :
    PostWalkPair
      (do
        let ms ← PhysMemWrite ad n acc none v1
        if IsFault__2 ms then HandleExternalWriteAbort ms ad n acc else pure ()
        k1)
      (do
        let ms ← PhysMemWrite ad n acc none v2
        if IsFault__2 ms then HandleExternalWriteAbort ms ad n acc else pure ()
        k2) :=
  ⟨fun D s1 s2 t1 t2 b1 b2 hlow h1 h2 => by
    obtain ⟨ms1, u1, ow1, ok1⟩ := bind_ok_elim h1
    obtain ⟨ms2, u2, ow2, ok2⟩ := bind_ok_elim h2
    obtain ⟨hf1, hf2, hp1a, hp2a, heva, hlowa⟩ :=
      physMemWrite_nonGic_pair ad n acc none v1 v2
        (isReleaseAccType_nonTtw hrelAcc none n ad.vaddress ad.paddress.address
         (Sail.BitVec.castWidth v1))
        hG D s1 s2 u1 u2 ms1 ms2 hlow ow1 ow2
    rw [hf1, isFault2_none] at ok1
    rw [hf2, isFault2_none] at ok2
    simp only [Bool.false_eq_true, ↓reduceIte] at ok1 ok2
    obtain ⟨hp1b, hp2b, hevb, hlowb⟩ :=
      hk.ok (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 u1))
        u1 u2 t1 t2 b1 b2 hlowa ok1 ok2
    refine ⟨hp1a.trans hp1b, hp2a.trans hp2b, ?_, ?_⟩
    · rw [eventDelta_concat hp1a hp1b, eventDelta_concat hp2a hp2b,
          List.map_append, List.map_append, heva, hevb]
    · refine LowEq.mono (fun pa h => ?_) hlowb
      rw [eventDelta_concat hp1a hp1b, contentWrittenBytes_append]
      rcases h with (hD | hW1) | hW2
      · exact .inl hD
      · exact .inr (List.mem_append_left _ hW1)
      · exact .inr (List.mem_append_right _ hW2)⟩

private theorem pwp_bind_physMemRead_map (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (hG : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false)
    {m : Nat} {β : Type} (k1 k2 : PhysMemRetStatus × BitVec m → SailM β)
    (hk : ∀ v1 v2, PostWalkPair (k1 (CreatePhysMemRetStatus .Fault_None, v1))
     (k2 (CreatePhysMemRetStatus .Fault_None, v2))) :
    PostWalkPair
      (((fun (x0, x1) => (x0, (Sail.BitVec.castWidth x1 : BitVec m))) <$> PhysMemRead ad n acc
        none) >>= k1)
      (((fun (x0, x1) => (x0, (Sail.BitVec.castWidth x1 : BitVec m))) <$> PhysMemRead ad n acc
        none) >>= k2) :=
  ⟨fun D s1 s2 t1 t2 b1 b2 hlow h1 h2 => by
    obtain ⟨w1, u1, om1, ok1⟩ := bind_ok_elim h1
    obtain ⟨w2, u2, om2, ok2⟩ := bind_ok_elim h2
    simp only [Functor.map, EStateM.map] at om1 om2
    cases or1 : PhysMemRead ad n acc none s1 with
    | error _ _ => rw [or1] at om1; cases om1
    | ok r1 u1' =>
      cases or2 : PhysMemRead ad n acc none s2 with
      | error _ _ => rw [or2] at om2; cases om2
      | ok r2 u2' =>
        rw [or1] at om1; rw [or2] at om2; cases om1; cases om2
        obtain ⟨hf1, hf2, hp1a, hp2a, heva, hlowa⟩ :=
          physMemRead_nonGic_pair ad n acc none hG D s1 s2 u1 u2 r1 r2 hlow or1 or2
        rw [hf1] at ok1; rw [hf2] at ok2
        obtain ⟨hp1b, hp2b, hevb, hlowb⟩ :=
          (hk (Sail.BitVec.castWidth r1.2) (Sail.BitVec.castWidth r2.2)).ok
            D u1 u2 t1 t2 b1 b2 hlowa ok1 ok2
        refine ⟨hp1a.trans hp1b, hp2a.trans hp2b, ?_, ?_⟩
        · rw [eventDelta_concat hp1a hp1b, eventDelta_concat hp2a hp2b,
              List.map_append, List.map_append, heva, hevb]
        · refine LowEq.mono (fun pa h => ?_) hlowb
          rw [eventDelta_concat hp1a hp1b, contentWrittenBytes_append]
          rcases h with hD | hW
          · exact .inl hD
          · exact .inr (List.mem_append_right _ hW)⟩

private theorem pwp_bind_physMemRead (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (hG : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false)
    {β : Type} (k1 k2 : PhysMemRetStatus × BitVec (8 * n) → SailM β)
    (hk : ∀ v1 v2, PostWalkPair (k1 (CreatePhysMemRetStatus .Fault_None, v1))
     (k2 (CreatePhysMemRetStatus .Fault_None, v2))) :
    PostWalkPair
      (PhysMemRead ad n acc none >>= k1)
      (PhysMemRead ad n acc none >>= k2) :=
  ⟨fun D s1 s2 t1 t2 b1 b2 hlow h1 h2 => by
    obtain ⟨r1, u1, or1, ok1⟩ := bind_ok_elim h1
    obtain ⟨r2, u2, or2, ok2⟩ := bind_ok_elim h2
    obtain ⟨hf1, hf2, hp1a, hp2a, heva, hlowa⟩ :=
      physMemRead_nonGic_pair ad n acc none hG D s1 s2 u1 u2 r1 r2 hlow or1 or2
    cases r1 with
    | mk f1 v1 =>
      cases r2 with
      | mk f2 v2 =>
        dsimp only at hf1 hf2; subst hf1; subst hf2
        obtain ⟨hp1b, hp2b, hevb, hlowb⟩ :=
          (hk v1 v2).ok D u1 u2 t1 t2 b1 b2 hlowa ok1 ok2
        refine ⟨hp1a.trans hp1b, hp2a.trans hp2b, ?_, ?_⟩
        · rw [eventDelta_concat hp1a hp1b, eventDelta_concat hp2a hp2b,
              List.map_append, List.map_append, heva, hevb]
        · refine LowEq.mono (fun pa h => ?_) hlowb
          rw [eventDelta_concat hp1a hp1b, contentWrittenBytes_append]
          rcases h with hD | hW
          · exact .inl hD
          · exact .inr (List.mem_append_right _ hW)⟩

private theorem pwp_bind_physMemWrite (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (v1 v2 : BitVec (8 * n))
    (hG : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false)
    (hrelAcc : isReleaseAccType acc)
    {β : Type} (k1 k2 : PhysMemRetStatus → SailM β)
    (hk : PostWalkPair (k1 (CreatePhysMemRetStatus .Fault_None))
     (k2 (CreatePhysMemRetStatus .Fault_None))) :
    PostWalkPair
      (PhysMemWrite ad n acc none v1 >>= k1)
      (PhysMemWrite ad n acc none v2 >>= k2) :=
  ⟨fun D s1 s2 t1 t2 b1 b2 hlow h1 h2 => by
    obtain ⟨ms1, u1, ow1, ok1⟩ := bind_ok_elim h1
    obtain ⟨ms2, u2, ow2, ok2⟩ := bind_ok_elim h2
    obtain ⟨hf1, hf2, hp1a, hp2a, heva, hlowa⟩ :=
      physMemWrite_nonGic_pair ad n acc none v1 v2
        (isReleaseAccType_nonTtw hrelAcc none n ad.vaddress ad.paddress.address
         (Sail.BitVec.castWidth v1))
        hG D s1 s2 u1 u2 ms1 ms2 hlow ow1 ow2
    rw [hf1] at ok1; rw [hf2] at ok2
    obtain ⟨hp1b, hp2b, hevb, hlowb⟩ :=
      hk.ok (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 u1))
        u1 u2 t1 t2 b1 b2 hlowa ok1 ok2
    refine ⟨hp1a.trans hp1b, hp2a.trans hp2b, ?_, ?_⟩
    · rw [eventDelta_concat hp1a hp1b, eventDelta_concat hp2a hp2b,
          List.map_append, List.map_append, heva, hevb]
    · refine LowEq.mono (fun pa h => ?_) hlowb
      rw [eventDelta_concat hp1a hp1b, contentWrittenBytes_append]
      rcases h with (hD | hW1) | hW2
      · exact .inl hD
      · exact .inr (List.mem_append_left _ hW1)
      · exact .inr (List.mem_append_right _ hW2)⟩

private theorem sailM_pure_bind {α β : Type} (a : α) (k : α → SailM β) :
    ((Pure.pure a : SailM α) >>= k) = k a := rfl

theorem physMemRead_nonGic_preserves_regs (ad : AddressDescriptor) (n : Nat)
    (acc : AccessDescriptor)
    (ti : Option TranslationInfo)
    (hG : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false)
    {s u : State} {r : PhysMemRetStatus × BitVec (8 * n)}
    (h : PhysMemRead ad n acc ti s = .ok r u) : u.regs = s.regs := by
  have hG' : ((n ≥b 4) &&
      (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address
        (Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1)) 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE))) = false := by
    have : Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1) = 55 := rfl
    rw [this, hG, Bool.and_false]
  unfold PhysMemRead at h; dsimp only at h
  split at h
  · next hc => exact absurd (hG'.symm.trans hc) Bool.false_ne_true
  · split at h
    · obtain ⟨_, rfl⟩ := pure_ok_elim h; rfl
    · obtain ⟨_, _, osr, op⟩ := bind_ok_elim h
      obtain ⟨_, rfl⟩ := pure_ok_elim op
      have ht := sail_mem_read_state_eq _ s u _ osr
      rw [ht]

private theorem pwp_forIn_rel {β : Type} (range : IntRange)
    (R : Int → β → β → Prop)
    (body1 body2 : Int → β → SailM (ForInStep β))
    (hstep : ∀ i (_hi : i ∈ range) v1 v2, R i v1 v2 →
      ∃ (_p : PostWalkPair (body1 i v1) (body2 i v2)),
        ∀ (D : Nat → Prop) (s1 s2 t1 t2 : State) (r1 r2 : ForInStep β),
          LowEq D s1 s2 → body1 i v1 s1 = .ok r1 t1 → body2 i v2 s2 = .ok r2 t2 →
          (∃ w1 w2, r1 = .yield w1 ∧ r2 = .yield w2 ∧ R (i + range.step) w1 w2)) :
    ∀ (v1 : β) (idx : Int) (al : (idx - range.start) % range.step = 0) (v2 : β), R idx v1 v2 →
      PostWalkPair
        (IntRange.forIn'.loop range (fun i _ v => body1 i v) v1 idx al)
        (IntRange.forIn'.loop range (fun i _ v => body2 i v) v2 idx al) := by
  intro v1 idx al
  induction v1, idx, al using IntRange.forIn'.loop.induct range with
  | case1 v1 idx al mem ih =>
    intro v2 hR
    refine ⟨fun D s1 s2 t1 t2 r1 r2 hlow h1 h2 => ?_⟩
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left mem] at h1 h2
    obtain ⟨w1, u1, ob1, ol1⟩ := bind_ok_elim h1
    obtain ⟨w2, u2, ob2, ol2⟩ := bind_ok_elim h2
    obtain ⟨hp, hrel⟩ := hstep idx mem v1 v2 hR
    obtain ⟨hp1a, hp2a, heva, hlowa⟩ := hp.ok D s1 s2 u1 u2 w1 w2 hlow ob1 ob2
    obtain ⟨y1, y2, rfl, rfl, hR'⟩ := hrel D s1 s2 u1 u2 w1 w2 hlow ob1 ob2
    dsimp only at ol1 ol2
    obtain ⟨hp1b, hp2b, hevb, hlowb⟩ :=
      (ih y1 y2 hR').ok
        (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 u1))
        u1 u2 t1 t2 r1 r2 hlowa ol1 ol2
    refine ⟨hp1a.trans hp1b, hp2a.trans hp2b, ?_, ?_⟩
    · rw [eventDelta_concat hp1a hp1b, eventDelta_concat hp2a hp2b,
          List.map_append, List.map_append, heva, hevb]
    · refine LowEq.mono (fun pa h => ?_) hlowb
      rw [eventDelta_concat hp1a hp1b, contentWrittenBytes_append]
      rcases h with (hD | hW1) | hW2
      · exact .inl hD
      · exact .inr (List.mem_append_left _ hW1)
      · exact .inr (List.mem_append_right _ hW2)
  | case2 v1 idx al out =>
    intro v2 _
    refine ⟨fun D s1 s2 t1 t2 r1 r2 hlow h1 h2 => ?_⟩
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right out] at h1 h2
    obtain ⟨rfl, rfl⟩ := pure_ok_elim h1
    obtain ⟨rfl, rfl⟩ := pure_ok_elim h2
    exact ⟨EventsPrefix.refl _, EventsPrefix.refl _, by simp [eventDelta],
      LowEq.mono (fun _ h => .inl h) hlow⟩

private theorem pwp_forIn {β : Type} (range : IntRange)
    (R : Int → β → β → Prop)
    (body1 body2 : Int → β → SailM (ForInStep β))
    (hstep : ∀ i (_hi : i ∈ range) v1 v2, R i v1 v2 →
      ∃ (_p : PostWalkPair (body1 i v1) (body2 i v2)),
        ∀ (D : Nat → Prop) (s1 s2 t1 t2 : State) (r1 r2 : ForInStep β),
          LowEq D s1 s2 → body1 i v1 s1 = .ok r1 t1 → body2 i v2 s2 = .ok r2 t2 →
          (∃ w1 w2, r1 = .yield w1 ∧ r2 = .yield w2 ∧ R (i + range.step) w1 w2))
    (v1 v2 : β) (hR0 : R range.start v1 v2) :
    PostWalkPair (forIn range v1 body1) (forIn range v2 body2) :=
  pwp_forIn_rel range R body1 body2 hstep v1 range.start (by simp) v2 hR0

private theorem memSingle_size_le_16 {size : Nat}
    (h : ((size == 1) || ((size == 2) || ((size == 4) || ((size == 8) || (size == 16))))) = true) :
    size ≤ 16 := by
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> omega

theorem memSingle_halfsize_lt_16 {size : Nat}
    (h : ((size == 1) || ((size == 2) || ((size == 4) || ((size == 8) || (size == 16))))) = true) :
    (0 : Int) ≤ ↑(Sail.Int.toNatChecked (Int.ediv (↑size) 2)) ∧
      (↑(Sail.Int.toNatChecked (Int.ediv (↑size) 2)) : Int) < 16 := by
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

theorem memSingle_stop_lt_16 {size : Nat}
    (h : ((size == 1) || ((size == 2) || ((size == 4) || ((size == 8) || (size == 16))))) = true) :
    (Sail.Int.toNatChecked (size -i 1) : Int) < 16 := by
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

theorem assert_ok_elim {s t : State} {u : Unit} (c : Bool) (msg : String)
    (h : ArmFull.assert c msg s = .ok u t) : c = true ∧ t = s := by
  unfold ArmFull.assert at h
  cases c with
  | false => cases h
  | true => cases h; exact ⟨rfl, rfl⟩


private theorem uc_featureImpl {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    r2.FeatureImpl = r1.FeatureImpl := by
  have h' : r2 = userContentOf r1 r2 := h
  simpa [userContentOf] using congrArg Regs.FeatureImpl h'

private theorem uc_pstate_el {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    (Register.PSTATE.get r2).EL = (Register.PSTATE.get r1).EL := by
  have h' : r2 = userContentOf r1 r2 := h
  simpa [userContentOf] using congrArg (fun r => r.PSTATE.EL) h'

private theorem uc_speInFlight {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    Register.SPESampleInFlight.get r2 = Register.SPESampleInFlight.get r1 := by
  have h' : r2 = userContentOf r1 r2 := h
  simpa [userContentOf, Register.SPESampleInFlight,
         Regs.ref_Bool] using congrArg Register.SPESampleInFlight.get h'

private theorem uc_speAddr {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    Register.SPESampleAddress.get r2 = Register.SPESampleAddress.get r1 := by
  have h' : r2 = userContentOf r1 r2 := h
  simpa [userContentOf, Register.SPESampleAddress,
         Regs.ref_Vector_BitVec_64_32] using congrArg Register.SPESampleAddress.get h'

private theorem uc_speAddrValid {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    Register.SPESampleAddressValid.get r2 = Register.SPESampleAddressValid.get r1 := by
  have h' : r2 = userContentOf r1 r2 := h
  simpa [userContentOf, Register.SPESampleAddressValid,
         Regs.ref_Vector_Bool_32] using congrArg Register.SPESampleAddressValid.get h'

private theorem uc_pmcr {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    Register.PMCR_EL0.get r2 = Register.PMCR_EL0.get r1 := by
  have h' : r2 = userContentOf r1 r2 := h
  simpa [userContentOf, Register.PMCR_EL0, Register.TPIDR_EL0, Register.TPIDR2_EL0,
         Register.SPSR_EL1, Register.SPSR_EL2, Regs.ref_BitVec_64, RegMap.set]
             using congrArg Register.PMCR_EL0.get h'

private theorem uc_mdcr {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    Register.MDCR_EL2.get r2 = Register.MDCR_EL2.get r1 := by
  have h' : r2 = userContentOf r1 r2 := h
  simpa [userContentOf, Register.MDCR_EL2, Register.TPIDR_EL0, Register.TPIDR2_EL0,
         Register.SPSR_EL1, Register.SPSR_EL2, Regs.ref_BitVec_64, RegMap.set]
             using congrArg Register.MDCR_EL2.get h'

theorem lqp_impdef_lse2 : LowEqPureAction (__IMPDEF_boolean "FEAT_LSE2: access is atomic") :=
  lqp_impdef_bool _

private theorem lqp_impdef_spe_nontbi : LowEqPureAction (__IMPDEF_boolean "SPE non-tbi tag is zero")
    :=
  lqp_impdef_bool _

theorem jp_ite_unit_ok_elim {α : Type} {c : Bool} {m : SailM Unit} {k : Unit → SailM α}
    {s t : State} {v : α}
    (h : (if c then m >>= k else k ()) s = .ok v t) :
    ∃ u, (if c then m else pure ()) s = .ok () u ∧ k () u = .ok v t := by
  cases c with
  | true => simp only [↓reduceIte] at h ⊢; obtain ⟨_, u, om, hk⟩ :=
    bind_ok_elim h; exact ⟨u, om, hk⟩
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢; exact ⟨s, rfl, h⟩

theorem jp_lse_ok_elim {α : Type} {c : Bool} {k1 k2 : PUnit → SailM α}
    {m1 m2 : SailM PUnit} (hm1 : LowEqPureAction m1) (hm2 : LowEqPureAction m2)
    (D : Nat → Prop) (s1 s2 t1 t2 : State) (v1 v2 : α)
    (hlow : LowEq D s1 s2)
    (h1 : (if c then m1 >>= k1 else m2 >>= k1) s1 = .ok v1 t1)
    (h2 : (if c then m1 >>= k2 else m2 >>= k2) s2 = .ok v2 t2) :
    ∃ s1d s2d, s1d.events = s1.events ∧ s2d.events = s2.events ∧
      s1d.regs = s1.regs ∧ s1d.mem = s1.mem ∧ LowEq D s1d s2d ∧
      k1 () s1d = .ok v1 t1 ∧ k2 () s2d = .ok v2 t2 := by
  cases c with
  | true =>
    simp only [↓reduceIte] at h1 h2
    obtain ⟨_, u1, om1, hk1⟩ := bind_ok_elim h1
    obtain ⟨_, u2, om2, hk2⟩ := bind_ok_elim h2
    obtain ⟨_, he1, he2, hr1, _, hm1', _, hlow'⟩ := hm1.ok D s1 s2 u1 u2 () () hlow om1 om2
    exact ⟨u1, u2, he1, he2, hr1, hm1', hlow', hk1, hk2⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
    obtain ⟨_, u1, om1, hk1⟩ := bind_ok_elim h1
    obtain ⟨_, u2, om2, hk2⟩ := bind_ok_elim h2
    obtain ⟨_, he1, he2, hr1, _, hm1', _, hlow'⟩ := hm2.ok D s1 s2 u1 u2 () () hlow om1 om2
    exact ⟨u1, u2, he1, he2, hr1, hm1', hlow', hk1, hk2⟩

/-! ## 6. Paired `AArch64_MemSingle_read__1` and `AArch64_MemSingle_set__1` -/

@[expose] public section

/-- Paired soundness for `AArch64_MemSingle_read__1` under `DataMemRelease`. -/
theorem memSingle_read_pair
    (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) (aligned ispair : Bool)
    (D : Nat → Prop) (s1 s2 t1 t2 : State) (v1 v2 : BitVec (size * 8))
    (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc)
    (hrel : DataMemRelease s1) (hlow : LowEq D s1 s2)
    (h1 : AArch64_MemSingle_read__1 va size acc aligned ispair s1 = .ok v1 t1)
    (h2 : AArch64_MemSingle_read__1 va size acc aligned ispair s2 = .ok v2 t2)
    (hpub : ∀ pa ∈ nonDataReadBytesV2 (eventDelta s1 t1), ¬ D pa) :
    EventsPrefix s1 t1 ∧ EventsPrefix s2 t2 ∧
      (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2 := by
  unfold AArch64_MemSingle_read__1 at h1 h2
  obtain ⟨_, s1a, oa1, h1⟩ := bind_ok_elim h1
  obtain ⟨_, s2a, oa2, h2⟩ := bind_ok_elim h2
  obtain ⟨hsz, hs1a⟩ := assert_ok_elim _ _ oa1
  obtain ⟨_, hs2a⟩ := assert_ok_elim _ _ oa2
  subst s1a; subst s2a
  have hsz16 : size ≤ 16 := memSingle_size_le_16 hsz
  obtain ⟨val0_1, s1b, ou1, h1⟩ := bind_ok_elim h1
  obtain ⟨val0_2, s2b, ou2, h2⟩ := bind_ok_elim h2
  have hlqp_ubv : LowEqPureAction
      (do (Sail.BitVec.castWidth) <$>
       (undefined_bitvector_at (← occLabel 1631) (Sail.Int.toNatChecked (size *i 8))) : SailM
           (BitVec (size * 8))) :=
    lqp_bind (lqp_occLabel 1631) fun lbl => lqp_map _ (lqp_choose_bv lbl _)
  obtain ⟨rfl, he1b, he2b, hr1b, hr2b, hm1b, hm2b, hlow_b⟩ :=
    hlqp_ubv.ok D s1 s2 s1b s2b val0_1 val0_2 hlow ou1 ou2
  obtain ⟨lse1, s1c, ol1, h1⟩ := bind_ok_elim h1
  obtain ⟨lse2, s2c, ol2, h2⟩ := bind_ok_elim h2
  obtain ⟨rfl, he1c, he2c, hr1c, hr2c, hm1c, hm2c, hlow_c⟩ :=
    (LQPLeaf.ArmFull.Functions.HaveLSE2Ext ()).ok D s1b s2b s1c s2c lse1 lse2 hlow_b ol1 ol2
  dsimp only at h1 h2
  obtain ⟨s1d, s2d, he1d, he2d, hr1d, hm1d, hlow_d, h1, h2⟩ :=
    jp_lse_ok_elim
      (lqp_bind (LQPLeaf.ArmFull.Functions.AllInAlignedQuantity va size 16) fun w => lqp_assert w _)
      (lqp_assert _ _) D s1c s2c t1 t2 v1 v2 hlow_c h1 h2
  obtain ⟨mte1, s1e, om1, h1⟩ := bind_ok_elim h1
  obtain ⟨mte2, s2e, om2, h2⟩ := bind_ok_elim h2
  have hr1_d : s1d.regs = s1.regs := hr1d.trans (hr1c.trans hr1b)
  have hm1_d : s1d.mem = s1.mem := hm1d.trans (hm1c.trans hm1b)
  have he1_d : s1d.events = s1.events := he1d.trans (he1c.trans he1b)
  have he2_d : s2d.events = s2.events := he2d.trans (he2c.trans he2b)
  have hlqp_mte : LowEqPureAction (do pure ((← HaveMTE2Ext ()) && acc.tagchecked)) :=
    lqp_bind (LQPLeaf.ArmFull.Functions.HaveMTE2Ext ()) fun b => lqp_pure (b && acc.tagchecked)
  obtain ⟨rfl, he1e, he2e, hr1e, hr2e, hm1e, hm2e, hlow_e⟩ :=
    hlqp_mte.ok D s1d s2d s1e s2e mte1 mte2 hlow_d om1 om2
  have hmte1_false : mte1 = false := by
    obtain ⟨mb, u, omb, op⟩ := bind_ok_elim om1
    obtain ⟨rfl, rfl⟩ := haveMTE2Ext_false (by rw [hr1_d]; exact hrel.ctrl.mte2Off) omb
    obtain ⟨rfl, _⟩ := pure_ok_elim op; rfl
  subst hmte1_false
  simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
  obtain ⟨acc1', s1f, oa1', h1⟩ := bind_ok_elim h1
  obtain ⟨acc2', s2f, oa2', h2⟩ := bind_ok_elim h2
  obtain ⟨ha1', hs1f⟩ := pure_ok_elim oa1'
  obtain ⟨ha2', hs2f⟩ := pure_ok_elim oa2'
  subst acc1'; subst acc2'; subst s1f; subst s2f
  obtain ⟨ad1, s1g, ot1, h1⟩ := bind_ok_elim h1
  obtain ⟨ad2, s2g, ot2, h2⟩ := bind_ok_elim h2
  have hr1_e : s1e.regs = s1.regs := hr1e.trans hr1_d
  have hm1_e : s1e.mem = s1.mem := hm1e.trans hm1_d
  have he1_e : s1e.events = s1.events := he1e.trans he1_d
  have he2_e : s2e.events = s2.events := he2e.trans he2_d
  have hts_e : TScope s1e := tscope_of_regs_eq (dataMemRelease_tscope hrel) hr1_e
  have haux_g := translateAddress_preservesReleaseCtrl va acc aligned size ot1
  have hnf1 : IsFault ad1 = false := by
    cases hf : IsFault ad1 with
    | false => rfl
    | true =>
      rw [hf] at h1; simp only [↓reduceIte] at h1
      obtain ⟨_, _, hab, _⟩ := bind_ok_elim h1
      exact (abort_noOk _ _ _ _ _ hab).elim
  rw [hnf1] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
  obtain ⟨tme1, s1i, otme1, h1⟩ := bind_ok_elim h1
  obtain ⟨rfl, hs1i⟩ := haveTME_false (by rw [featureAt_congr haux_g.1,
                                              featureAt_congr (congrArg Regs.FeatureImpl hr1_e)];
                                              exact hrel.ctrl.tmeOff) otme1; subst s1i
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  obtain ⟨mte1b, s1j, om1b, h1⟩ := bind_ok_elim h1
  have hmte1b : mte1b = false ∧ s1j = s1g := by
    obtain ⟨mb, u, omb, op⟩ := bind_ok_elim om1b
    obtain ⟨rfl, rfl⟩ := haveMTE2Ext_false (by rw [featureAt_congr haux_g.1,
                                                   featureAt_congr
                                                     (congrArg Regs.FeatureImpl hr1_e)]; exact
                                                     hrel.ctrl.mte2Off) omb
    obtain ⟨rfl, rfl⟩ := pure_ok_elim op; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, hs1j⟩ := hmte1b; subst s1j
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  obtain ⟨spe1, s1k, ospe1, h1⟩ := bind_ok_elim h1
  obtain ⟨rfl, hs1k⟩ := readReg_speInFlight_false (by rw [haux_g.2,
                                                          hr1_e]; exact hrel.ctrl.speNotInFlight)
                                                          ospe1; subst s1k
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  have hG_off : ∀ (off : Int), 0 ≤ off → off < 16 →
      (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb
                                        (BitVec.addInt ad1.paddress.address off) 55 16) ==
        Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false :=
    hrel.ctrl.noGicTrans s1e va acc aligned size ad1 s1g hm1_e (.inl (by assumption)) hel (by assumption) ot1 (by assumption)
  have hG0 : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad1.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false := by
    simpa [bv_addInt_zero] using hG_off 0 (by omega) (by omega)
  have hlqp_atomic_init : LowEqPureAction (do undefined_bool_at (← occLabel 1632) ()) :=
    lqp_bind (lqp_occLabel 1632) fun lbl => lqp_choose_bool lbl
  have hlqp_atomic : ∀ (at0 : Bool), LowEqPureAction (
      if (((BEq.beq ad1.memattrs.memtype MemType.MemType_Normal) &&
           (ad1.memattrs.inner.attrs == MemAttr_WB)) && (ad1.memattrs.outer.attrs == MemAttr_WB))
      then (pure true : SailM Bool)
      else
        if ((((acc.exclusive || acc.atomicop) || acc.acqsc) || acc.acqpc) || acc.relsc)
        then
          (do
            let w__13 ← (if (! aligned) then
                         (do let w__12 ← ConstrainUnpredictableBool
                          Unpredictable.Unpredictable_MISALIGNEDATOMIC
                          pure (! w__12)) else pure false)
            if w__13 then (do let w__14 ← AlignmentFault acc; AArch64_Abort va w__14; pure at0) else
              pure true)
        else
          if aligned then pure (! ispair) else __IMPDEF_boolean "FEAT_LSE2: access is atomic") := by
    intro at0
    split
    · exact lqp_pure true
    · split
      · refine lqp_bind ?_ fun w13 => ?_
        · split
          · exact lqp_bind (LQPLeaf.ArmFull.Functions.ConstrainUnpredictableBool _) fun b => lqp_pure (! b)
          · exact lqp_pure false
        · split
          · exact ⟨fun _ _ _ _ _ _ _ _ h1 _ => by
              obtain ⟨_, _, _, ha⟩ := bind_ok_elim h1
              obtain ⟨_, _, hab, _⟩ := bind_ok_elim ha
              exact (abort_noOk _ _ _ _ _ hab).elim, trivial⟩
          · exact lqp_pure true
      · split
        · exact lqp_pure (! ispair)
        · exact lqp_impdef_lse2
  have hp_tail1 : EventsPrefix s1g t1 := by
    refine ((?_ : PostWalkPair _ _).ok (fun _ => False) s1g s1g t1 t1 v1 v1
      ⟨UserContentRegsEq.refl _, fun _ _ => rfl, rfl⟩ h1 h1).1
    refine pwp_bind_lqp hlqp_atomic_init fun at0 =>
      pwp_bind_lqp (hlqp_atomic at0) fun at1 =>
      pwp_bind_lqp (lqp_bind (lqp_occLabel 1633) fun l => lqp_undefined_PhysMemRetStatus l) fun ms0 => ?_
    cases at1 with
    | true =>
      refine pwp_bind_physMemRead_map ad1 size acc hG0 _ _ fun _ _ => ?_
      dsimp only; rw [isFault2_none]; simp only [Bool.false_eq_true,
                                                 ↓reduceIte]; (try rw [sailM_pure_bind]);
                                                 (try dsimp +zeta only); exact pwp_pure _ _
    | false =>
      cases hap : (aligned && ispair) with
      | true =>
        refine pwp_bind_lqp (lqp_assert _ _) fun _ => ?_
        have hhs := memSingle_halfsize_lt_16 hsz
        have hG_hi := hG_off _ hhs.1 hhs.2
        refine pwp_bind_lqp (lqp_bind (lqp_occLabel 1634) fun l => lqp_map _ (lqp_choose_bv l _))
            fun _ =>
          pwp_bind_lqp (lqp_bind (lqp_occLabel 1635) fun l => lqp_map _ (lqp_choose_bv l _)) fun _ =>
          ⟨fun D' s1' s2' t1' t2' r1' r2' hlow' hb1 hb2 => by
            obtain ⟨w1a, u1a, om1a, hb1⟩ := bind_ok_elim hb1
            obtain ⟨w2a, u2a, om2a, hb2⟩ := bind_ok_elim hb2
            simp only [Functor.map, EStateM.map] at om1a om2a
            let hs0 : Nat := Sail.Int.toNatChecked (Int.ediv (↑size) 2)
            cases or1a : PhysMemRead ad1 hs0 acc none s1' with
            | error _ _ => rw [or1a] at om1a; cases om1a
            | ok pr1a _ =>
              cases or2a : PhysMemRead ad1 hs0 acc none s2' with
              | error _ _ => rw [or2a] at om2a; cases om2a
              | ok pr2a _ =>
                rw [or1a] at om1a; rw [or2a] at om2a; cases om1a; cases om2a
                obtain ⟨hf1a, hf2a, hp1a, hp2a, heva, hlowa⟩ :=
                  physMemRead_nonGic_pair ad1 hs0 acc none hG0 D' s1' s2' u1a u2a pr1a pr2a hlow'
                      or1a or2a
                dsimp +zeta only at hb1 hb2
                rw [hf1a, isFault2_none] at hb1; simp only [Bool.false_eq_true, ↓reduceIte] at hb1
                rw [hf2a, isFault2_none] at hb2; simp only [Bool.false_eq_true, ↓reduceIte] at hb2
                obtain ⟨w1b, u1b, om1b, hb1⟩ := bind_ok_elim hb1
                obtain ⟨w2b, u2b, om2b, hb2⟩ := bind_ok_elim hb2
                simp only [Functor.map, EStateM.map] at om1b om2b
                let hs : Nat := Sail.Int.toNatChecked (Int.ediv (↑size) 2)
                let ad_hi : AddressDescriptor :=
                    { ad1 with paddress :=
                      { ad1.paddress with address := BitVec.addInt ad1.paddress.address ↑hs } }
                cases or1b : PhysMemRead ad_hi hs acc none u1a with
                | error _ _ => rw [or1b] at om1b; cases om1b
                | ok pr1b _ =>
                  cases or2b : PhysMemRead ad_hi hs acc none u2a with
                  | error _ _ => rw [or2b] at om2b; cases om2b
                  | ok pr2b _ =>
                    rw [or1b] at om1b; rw [or2b] at om2b; cases om1b; cases om2b
                    obtain ⟨hf1b, hf2b, hp1b, hp2b, hevb, hlowb⟩ :=
                      physMemRead_nonGic_pair ad_hi hs acc none hG_hi D' u1a u2a u1b u2b pr1b pr2b
                          hlowa or1b or2b
                    dsimp +zeta only at hb1 hb2
                    rw [hf1b, isFault2_none] at hb1
                    simp only [Bool.false_eq_true, ↓reduceIte] at hb1
                    rw [hf2b, isFault2_none] at hb2
                    simp only [Bool.false_eq_true, ↓reduceIte] at hb2
                    obtain ⟨_, rfl⟩ := pure_ok_elim hb1
                    obtain ⟨_, rfl⟩ := pure_ok_elim hb2
                    refine ⟨hp1a.trans hp1b, hp2a.trans hp2b, ?_,
                            LowEq.mono (fun _ h => .inl h) hlowb⟩
                    rw [eventDelta_concat hp1a hp1b, eventDelta_concat hp2a hp2b, List.map_append,
                        List.map_append, heva, hevb]⟩
      | false =>
        refine pwp_bind_any ?_ (fun _ _ => pwp_pure _ _)
        let rng : IntRange := [0 : Sail.Int.toNatChecked (size -i 1) : 1]i
        let R : Int → (AddressDescriptor × PhysMemRetStatus × BitVec (size * 8)) →
            (AddressDescriptor × PhysMemRetStatus × BitVec (size * 8)) → Prop :=
          fun i x y =>
            x.1 = { ad1 with paddress :=
              { ad1.paddress with address := BitVec.addInt ad1.paddress.address i } } ∧
            y.1 = { ad1 with paddress :=
              { ad1.paddress with address := BitVec.addInt ad1.paddress.address i } }
        have hR0 : R rng.start (ad1, ms0, val0_1) (ad1, ms0, val0_1) := by
          simp [R, rng, bv_addInt_zero]
        refine pwp_bind_any ?_ (fun _ _ => pwp_pure _ _)
        refine pwp_forIn rng R _ _ (fun i hi x y hR => ?_) (ad1, ms0, val0_1) (ad1, ms0, val0_1) hR0
        have hi' : 0 ≤ i ∧ i ≤ ↑(Sail.Int.toNatChecked (size -i 1)) := by
          simpa [rng] using hi.left
        have hi0 : 0 ≤ i := hi'.1
        have hstop := memSingle_stop_lt_16 hsz
        have hi16 : i < 16 := by omega
        have hGi :
            (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb x.1.paddress.address 55 16) ==
            Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false := by
          rw [hR.1]; exact hG_off i hi0 hi16
        have hxy : y.1 = x.1 := hR.2.trans hR.1.symm
        rw [hxy]
        refine ⟨⟨fun D' s1' s2' t1' t2' r1' r2' hlow' hb1 hb2 => by
          obtain ⟨pr1', u1', or1', hb1⟩ := bind_ok_elim hb1
          obtain ⟨pr2', u2', or2', hb2⟩ := bind_ok_elim hb2
          obtain ⟨hf1', hf2', hp1', hp2', hev', hlow''⟩ :=
            physMemRead_nonGic_pair x.1 1 acc none hGi D' s1' s2' u1' u2' pr1' pr2' hlow' or1' or2'
          rw [hf1', isFault2_none] at hb1; simp only [Bool.false_eq_true, ↓reduceIte] at hb1
          rw [hf2', isFault2_none] at hb2; simp only [Bool.false_eq_true, ↓reduceIte] at hb2
          obtain ⟨_, rfl⟩ := pure_ok_elim hb1
          obtain ⟨_, rfl⟩ := pure_ok_elim hb2
          exact ⟨hp1', hp2', hev', LowEq.mono (fun _ h => .inl h) hlow''⟩⟩, ?_⟩
        intro D' s1' s2' t1' t2' r1' r2' hlow' hb1 hb2
        obtain ⟨w1', u1', or1', ok1'⟩ := bind_ok_elim hb1
        obtain ⟨w2', u2', or2', ok2'⟩ := bind_ok_elim hb2
        obtain ⟨hf1', hf2', _, _, _, _⟩ :=
          physMemRead_nonGic_pair x.1 1 acc none hGi D' s1' s2' u1' u2' w1' w2' hlow' or1' or2'
        rw [hf1', isFault2_none] at ok1'; simp only [Bool.false_eq_true, ↓reduceIte] at ok1'
        rw [hf2', isFault2_none] at ok2'; simp only [Bool.false_eq_true, ↓reduceIte] at ok2'
        obtain ⟨rfl, _⟩ := pure_ok_elim ok1'
        obtain ⟨rfl, _⟩ := pure_ok_elim ok2'
        refine ⟨_, _, rfl, rfl, ?_, ?_⟩
        · simp [R, rng, hR.1, bv_addInt_addInt]
        · simp [R, rng, hR.1, bv_addInt_addInt]
  have ⟨hp_walk1, hng1⟩ := translateAddress_nonGicNonExplicit va acc aligned size hel s1e s1g ad1
    hts_e.1.1 hts_e.1.2 hts_e.2.1 hts_e.2.2.1 hts_e.2.2.2 ot1
  have hnon1 := (nonGicNonExplicit_to_dataVATraceV2_nil hng1
    (hrel.ctrl.noGicWalk s1e va acc aligned size ad1 s1g hm1_e (.inl (by assumption)) hel
     (by assumption) ot1)).1
  have hwalkPub : ∀ pa ∈ (eventDelta s1e s1g).flatMap readBytes, ¬ D pa := by
    intro pa hpa
    apply hpub pa
    have hde : eventDelta s1 t1 = eventDelta s1e s1g ++ eventDelta s1g t1 := by
      have : eventDelta s1 t1 = eventDelta s1e t1 := by simp [eventDelta, he1_e]
      rw [this, eventDelta_concat hp_walk1 hp_tail1]
    rw [hde, nonDataReadBytesV2_append]
    exact List.mem_append_left _ (readBytes_subset_nonDataReadBytesV2 hnon1 pa hpa)
  obtain ⟨rfl, hp1w, hp2w, hevw, hlow_g⟩ :=
    translateAddress_lowEq_pair walkLeak_of_tscope D s1e s2e s1g s2g va acc aligned size ad1 ad2
      hts_e hts_e.1.1 hts_e.1.2 hel hlow_e ot1 ot2 hwalkPub
  rw [hnf1] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
  have hfe2 : s2g.regs.FeatureImpl = s1g.regs.FeatureImpl := uc_featureImpl hlow_g.regs
  have hspe2 : Register.SPESampleInFlight.get s2g.regs = Register.SPESampleInFlight.get s1g.regs :=
    uc_speInFlight hlow_g.regs
  obtain ⟨tme2, s2i, otme2, h2⟩ := bind_ok_elim h2
  obtain ⟨rfl, hs2i⟩ := haveTME_false (by rw [featureAt_congr hfe2, featureAt_congr haux_g.1,
                                              featureAt_congr (congrArg Regs.FeatureImpl hr1_e)];
                                              exact hrel.ctrl.tmeOff) otme2; subst s2i
  simp only [Bool.false_eq_true, ↓reduceIte] at h2
  obtain ⟨mte2b, s2j, om2b, h2⟩ := bind_ok_elim h2
  have hmte2b : mte2b = false ∧ s2j = s2g := by
    obtain ⟨mb, u, omb, op⟩ := bind_ok_elim om2b
    obtain ⟨rfl, rfl⟩ := haveMTE2Ext_false (by rw [featureAt_congr hfe2, featureAt_congr haux_g.1,
                                                   featureAt_congr
                                                     (congrArg Regs.FeatureImpl hr1_e)]; exact
                                                     hrel.ctrl.mte2Off) omb
    obtain ⟨rfl, rfl⟩ := pure_ok_elim op; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, hs2j⟩ := hmte2b; subst s2j
  simp only [Bool.false_eq_true, ↓reduceIte] at h2
  obtain ⟨spe2, s2k, ospe2, h2⟩ := bind_ok_elim h2
  obtain ⟨rfl, hs2k⟩ := readReg_speInFlight_false (by rw [hspe2, haux_g.2,
                                                          hr1_e]; exact hrel.ctrl.speNotInFlight)
                                                          ospe2; subst s2k
  simp only [Bool.false_eq_true, ↓reduceIte] at h2
  have htail_res : EventsPrefix s1g t1 ∧ EventsPrefix s2g t2 ∧
      (eventDelta s1g t1).map eraseValue = (eventDelta s2g t2).map eraseValue ∧
      LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1g t1)) t1 t2 := by
    refine (?_ : PostWalkPair _ _).ok D s1g s2g t1 t2 v1 v2 hlow_g h1 h2
    refine pwp_bind_lqp hlqp_atomic_init fun at0 =>
      pwp_bind_lqp (hlqp_atomic at0) fun at1 =>
      pwp_bind_lqp (lqp_bind (lqp_occLabel 1633) fun l => lqp_undefined_PhysMemRetStatus l) fun ms0 => ?_
    cases at1 with
    | true =>
      refine pwp_bind_physMemRead_map ad1 size acc hG0 _ _ fun _ _ => ?_
      dsimp only; rw [isFault2_none]; simp only [Bool.false_eq_true,
                                                 ↓reduceIte]; (try rw [sailM_pure_bind]);
                                                 (try dsimp +zeta only); exact pwp_pure _ _
    | false =>
      cases hap : (aligned && ispair) with
      | true =>
        refine pwp_bind_lqp (lqp_assert _ _) fun _ => ?_
        have hhs := memSingle_halfsize_lt_16 hsz
        have hG_hi := hG_off _ hhs.1 hhs.2
        refine pwp_bind_lqp (lqp_bind (lqp_occLabel 1634) fun l => lqp_map _ (lqp_choose_bv l _))
            fun _ =>
          pwp_bind_lqp (lqp_bind (lqp_occLabel 1635) fun l => lqp_map _ (lqp_choose_bv l _)) fun _ =>
          ⟨fun D' s1' s2' t1' t2' r1' r2' hlow' hb1 hb2 => by
            obtain ⟨w1a, u1a, om1a, hb1⟩ := bind_ok_elim hb1
            obtain ⟨w2a, u2a, om2a, hb2⟩ := bind_ok_elim hb2
            simp only [Functor.map, EStateM.map] at om1a om2a
            let hs0 : Nat := Sail.Int.toNatChecked (Int.ediv (↑size) 2)
            cases or1a : PhysMemRead ad1 hs0 acc none s1' with
            | error _ _ => rw [or1a] at om1a; cases om1a
            | ok pr1a _ =>
              cases or2a : PhysMemRead ad1 hs0 acc none s2' with
              | error _ _ => rw [or2a] at om2a; cases om2a
              | ok pr2a _ =>
                rw [or1a] at om1a; rw [or2a] at om2a; cases om1a; cases om2a
                obtain ⟨hf1a, hf2a, hp1a, hp2a, heva, hlowa⟩ :=
                  physMemRead_nonGic_pair ad1 hs0 acc none hG0 D' s1' s2' u1a u2a pr1a pr2a hlow'
                      or1a or2a
                dsimp +zeta only at hb1 hb2
                rw [hf1a, isFault2_none] at hb1; simp only [Bool.false_eq_true, ↓reduceIte] at hb1
                rw [hf2a, isFault2_none] at hb2; simp only [Bool.false_eq_true, ↓reduceIte] at hb2
                obtain ⟨w1b, u1b, om1b, hb1⟩ := bind_ok_elim hb1
                obtain ⟨w2b, u2b, om2b, hb2⟩ := bind_ok_elim hb2
                simp only [Functor.map, EStateM.map] at om1b om2b
                let hs : Nat := Sail.Int.toNatChecked (Int.ediv (↑size) 2)
                let ad_hi : AddressDescriptor :=
                    { ad1 with paddress :=
                      { ad1.paddress with address := BitVec.addInt ad1.paddress.address ↑hs } }
                cases or1b : PhysMemRead ad_hi hs acc none u1a with
                | error _ _ => rw [or1b] at om1b; cases om1b
                | ok pr1b _ =>
                  cases or2b : PhysMemRead ad_hi hs acc none u2a with
                  | error _ _ => rw [or2b] at om2b; cases om2b
                  | ok pr2b _ =>
                    rw [or1b] at om1b; rw [or2b] at om2b; cases om1b; cases om2b
                    obtain ⟨hf1b, hf2b, hp1b, hp2b, hevb, hlowb⟩ :=
                      physMemRead_nonGic_pair ad_hi hs acc none hG_hi D' u1a u2a u1b u2b pr1b pr2b
                          hlowa or1b or2b
                    dsimp +zeta only at hb1 hb2
                    rw [hf1b, isFault2_none] at hb1
                    simp only [Bool.false_eq_true, ↓reduceIte] at hb1
                    rw [hf2b, isFault2_none] at hb2
                    simp only [Bool.false_eq_true, ↓reduceIte] at hb2
                    obtain ⟨_, rfl⟩ := pure_ok_elim hb1
                    obtain ⟨_, rfl⟩ := pure_ok_elim hb2
                    refine ⟨hp1a.trans hp1b, hp2a.trans hp2b, ?_,
                            LowEq.mono (fun _ h => .inl h) hlowb⟩
                    rw [eventDelta_concat hp1a hp1b, eventDelta_concat hp2a hp2b, List.map_append,
                        List.map_append, heva, hevb]⟩
      | false =>
        refine pwp_bind_any ?_ (fun _ _ => pwp_pure _ _)
        let rng : IntRange := [0 : Sail.Int.toNatChecked (size -i 1) : 1]i
        let R : Int → (AddressDescriptor × PhysMemRetStatus × BitVec (size * 8)) →
            (AddressDescriptor × PhysMemRetStatus × BitVec (size * 8)) → Prop :=
          fun i x y =>
            x.1 = { ad1 with paddress :=
              { ad1.paddress with address := BitVec.addInt ad1.paddress.address i } } ∧
            y.1 = { ad1 with paddress :=
              { ad1.paddress with address := BitVec.addInt ad1.paddress.address i } }
        have hR0 : R rng.start (ad1, ms0, val0_1) (ad1, ms0, val0_1) := by
          simp [R, rng, bv_addInt_zero]
        refine pwp_bind_any ?_ (fun _ _ => pwp_pure _ _)
        refine pwp_forIn rng R _ _ (fun i hi x y hR => ?_) (ad1, ms0, val0_1) (ad1, ms0, val0_1) hR0
        have hi' : 0 ≤ i ∧ i ≤ ↑(Sail.Int.toNatChecked (size -i 1)) := by
          simpa [rng] using hi.left
        have hi0 : 0 ≤ i := hi'.1
        have hstop := memSingle_stop_lt_16 hsz
        have hi16 : i < 16 := by omega
        have hGi :
            (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb x.1.paddress.address 55 16) ==
            Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false := by
          rw [hR.1]; exact hG_off i hi0 hi16
        have hxy : y.1 = x.1 := hR.2.trans hR.1.symm
        rw [hxy]
        refine ⟨⟨fun D' s1' s2' t1' t2' r1' r2' hlow' hb1 hb2 => by
          obtain ⟨pr1', u1', or1', hb1⟩ := bind_ok_elim hb1
          obtain ⟨pr2', u2', or2', hb2⟩ := bind_ok_elim hb2
          obtain ⟨hf1', hf2', hp1', hp2', hev', hlow''⟩ :=
            physMemRead_nonGic_pair x.1 1 acc none hGi D' s1' s2' u1' u2' pr1' pr2' hlow' or1' or2'
          rw [hf1', isFault2_none] at hb1; simp only [Bool.false_eq_true, ↓reduceIte] at hb1
          rw [hf2', isFault2_none] at hb2; simp only [Bool.false_eq_true, ↓reduceIte] at hb2
          obtain ⟨_, rfl⟩ := pure_ok_elim hb1
          obtain ⟨_, rfl⟩ := pure_ok_elim hb2
          exact ⟨hp1', hp2', hev', LowEq.mono (fun _ h => .inl h) hlow''⟩⟩, ?_⟩
        intro D' s1' s2' t1' t2' r1' r2' hlow' hb1 hb2
        obtain ⟨w1', u1', or1', ok1'⟩ := bind_ok_elim hb1
        obtain ⟨w2', u2', or2', ok2'⟩ := bind_ok_elim hb2
        obtain ⟨hf1', hf2', _, _, _, _⟩ :=
          physMemRead_nonGic_pair x.1 1 acc none hGi D' s1' s2' u1' u2' w1' w2' hlow' or1' or2'
        rw [hf1', isFault2_none] at ok1'; simp only [Bool.false_eq_true, ↓reduceIte] at ok1'
        rw [hf2', isFault2_none] at ok2'; simp only [Bool.false_eq_true, ↓reduceIte] at ok2'
        obtain ⟨rfl, _⟩ := pure_ok_elim ok1'
        obtain ⟨rfl, _⟩ := pure_ok_elim ok2'
        refine ⟨_, _, rfl, rfl, ?_, ?_⟩
        · simp [R, rng, hR.1, bv_addInt_addInt]
        · simp [R, rng, hR.1, bv_addInt_addInt]
  obtain ⟨hp1t, hp2t, hevt, hlow_t⟩ := htail_res
  refine ⟨(EventsPrefix.of_eq he1_e).trans (hp1w.trans hp1t),
    (EventsPrefix.of_eq he2_e).trans (hp2w.trans hp2t), ?_, ?_⟩
  · have hd1 : eventDelta s1 t1 = eventDelta s1e s1g ++ eventDelta s1g t1 := by
      have : eventDelta s1 t1 = eventDelta s1e t1 := by simp [eventDelta, he1_e]
      rw [this, eventDelta_concat hp1w hp1t]
    have hd2 : eventDelta s2 t2 = eventDelta s2e s2g ++ eventDelta s2g t2 := by
      have : eventDelta s2 t2 = eventDelta s2e t2 := by simp [eventDelta, he2_e]
      rw [this, eventDelta_concat hp2w hp2t]
    rw [hd1, hd2, List.map_append, List.map_append, hevw, hevt]
  · refine LowEq.mono (fun pa h => ?_) hlow_t
    have hd1 : eventDelta s1 t1 = eventDelta s1e s1g ++ eventDelta s1g t1 := by
      have : eventDelta s1 t1 = eventDelta s1e t1 := by simp [eventDelta, he1_e]
      rw [this, eventDelta_concat hp1w hp1t]
    rw [hd1, contentWrittenBytes_append]
    rcases h with hD | hW
    · exact .inl hD
    · exact .inr (List.mem_append_right _ hW)

/-- Paired soundness for `AArch64_MemSingle_set__1` under `DataMemRelease` (covers both GPR and
    ASIMD). -/
theorem memSingle_set_pair
    (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) (aligned ispair : Bool)
    (v1 v2 : BitVec (size * 8))
    (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc)
    (D : Nat → Prop) (s1 s2 t1 t2 : State)
    (hrel : DataMemRelease s1) (hlow : LowEq D s1 s2)
    (h1 : AArch64_MemSingle_set__1 va size acc aligned ispair v1 s1 = .ok () t1)
    (h2 : AArch64_MemSingle_set__1 va size acc aligned ispair v2 s2 = .ok () t2)
    (hpub : ∀ pa ∈ nonDataReadBytesV2 (eventDelta s1 t1), ¬ D pa) :
    EventsPrefix s1 t1 ∧ EventsPrefix s2 t2 ∧
      (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2 := by
  unfold AArch64_MemSingle_set__1 at h1 h2
  obtain ⟨_, s1a, oa1, h1⟩ := bind_ok_elim h1
  obtain ⟨_, s2a, oa2, h2⟩ := bind_ok_elim h2
  obtain ⟨hsz, hs1a⟩ := assert_ok_elim _ _ oa1
  obtain ⟨_, hs2a⟩ := assert_ok_elim _ _ oa2
  subst s1a; subst s2a
  have hsz16 : size ≤ 16 := memSingle_size_le_16 hsz
  obtain ⟨lse1, s1c, ol1, h1⟩ := bind_ok_elim h1
  obtain ⟨lse2, s2c, ol2, h2⟩ := bind_ok_elim h2
  obtain ⟨rfl, he1c, he2c, hr1c, hr2c, hm1c, hm2c, hlow_c⟩ :=
    (LQPLeaf.ArmFull.Functions.HaveLSE2Ext ()).ok D s1 s2 s1c s2c lse1 lse2 hlow ol1 ol2
  dsimp only at h1 h2
  obtain ⟨s1d, s2d, he1d, he2d, hr1d, hm1d, hlow_d, h1, h2⟩ :=
    jp_lse_ok_elim
      (lqp_bind (LQPLeaf.ArmFull.Functions.AllInAlignedQuantity va size 16) fun w => lqp_assert w _)
      (lqp_assert _ _) D s1c s2c t1 t2 () () hlow_c h1 h2
  obtain ⟨mte1, s1e, om1, h1⟩ := bind_ok_elim h1
  obtain ⟨mte2, s2e, om2, h2⟩ := bind_ok_elim h2
  have hr1_d : s1d.regs = s1.regs := hr1d.trans hr1c
  have hm1_d : s1d.mem = s1.mem := hm1d.trans hm1c
  have he1_d : s1d.events = s1.events := he1d.trans he1c
  have he2_d : s2d.events = s2.events := he2d.trans he2c
  have hlqp_mte : LowEqPureAction (do pure ((← HaveMTE2Ext ()) && acc.tagchecked)) :=
    lqp_bind (LQPLeaf.ArmFull.Functions.HaveMTE2Ext ()) fun b => lqp_pure (b && acc.tagchecked)
  obtain ⟨rfl, he1e, he2e, hr1e, hr2e, hm1e, hm2e, hlow_e⟩ :=
    hlqp_mte.ok D s1d s2d s1e s2e mte1 mte2 hlow_d om1 om2
  have hmte1_false : mte1 = false := by
    obtain ⟨mb, u, omb, op⟩ := bind_ok_elim om1
    obtain ⟨rfl, rfl⟩ := haveMTE2Ext_false (by rw [hr1_d]; exact hrel.ctrl.mte2Off) omb
    obtain ⟨rfl, _⟩ := pure_ok_elim op; rfl
  subst hmte1_false
  simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
  obtain ⟨acc1', s1f, oa1', h1⟩ := bind_ok_elim h1
  obtain ⟨acc2', s2f, oa2', h2⟩ := bind_ok_elim h2
  obtain ⟨ha1', hs1f⟩ := pure_ok_elim oa1'
  obtain ⟨ha2', hs2f⟩ := pure_ok_elim oa2'
  subst acc1'; subst acc2'; subst s1f; subst s2f
  obtain ⟨ad1, s1g, ot1, h1⟩ := bind_ok_elim h1
  obtain ⟨ad2, s2g, ot2, h2⟩ := bind_ok_elim h2
  have hr1_e : s1e.regs = s1.regs := hr1e.trans hr1_d
  have hm1_e : s1e.mem = s1.mem := hm1e.trans hm1_d
  have he1_e : s1e.events = s1.events := he1e.trans he1_d
  have he2_e : s2e.events = s2.events := he2e.trans he2_d
  have hts_e : TScope s1e := tscope_of_regs_eq (dataMemRelease_tscope hrel) hr1_e
  have haux_g := translateAddress_preservesReleaseCtrl va acc aligned size ot1
  have hnf1 : IsFault ad1 = false := by
    cases hf : IsFault ad1 with
    | false => rfl
    | true =>
      rw [hf] at h1; simp only [↓reduceIte] at h1
      obtain ⟨_, _, hab, _⟩ := bind_ok_elim h1
      exact (abort_noOk _ _ _ _ _ hab).elim
  rw [hnf1] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
  obtain ⟨tme1, s1i, otme1, h1⟩ := bind_ok_elim h1
  obtain ⟨rfl, hs1i⟩ := haveTME_false (by rw [featureAt_congr haux_g.1,
                                              featureAt_congr (congrArg Regs.FeatureImpl hr1_e)];
                                              exact hrel.ctrl.tmeOff) otme1; subst s1i
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  obtain ⟨mte1b, s1j, om1b, h1⟩ := bind_ok_elim h1
  have hmte1b : mte1b = false ∧ s1j = s1g := by
    obtain ⟨mb, u, omb, op⟩ := bind_ok_elim om1b
    obtain ⟨rfl, rfl⟩ := haveMTE2Ext_false (by rw [featureAt_congr haux_g.1,
                                                   featureAt_congr
                                                     (congrArg Regs.FeatureImpl hr1_e)]; exact
                                                     hrel.ctrl.mte2Off) omb
    obtain ⟨rfl, rfl⟩ := pure_ok_elim op; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, hs1j⟩ := hmte1b; subst s1j
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  obtain ⟨spe1, s1k, ospe1, h1⟩ := bind_ok_elim h1
  obtain ⟨rfl, hs1k⟩ := readReg_speInFlight_false (by rw [haux_g.2,
                                                          hr1_e]; exact hrel.ctrl.speNotInFlight)
                                                          ospe1; subst s1k
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  have hG_off : ∀ (off : Int), 0 ≤ off → off < 16 →
      (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb
                                        (BitVec.addInt ad1.paddress.address off) 55 16) ==
        Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false :=
    hrel.ctrl.noGicTrans s1e va acc aligned size ad1 s1g hm1_e (.inl (by assumption)) hel (by assumption) ot1 (by assumption)
  have hG0 : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad1.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false := by
    simpa [bv_addInt_zero] using hG_off 0 (by omega) (by omega)
  have hlqp_atomic : ∀ (at0 : Bool), LowEqPureAction (
      if (((BEq.beq ad1.memattrs.memtype MemType.MemType_Normal) &&
           (ad1.memattrs.inner.attrs == MemAttr_WB)) && (ad1.memattrs.outer.attrs == MemAttr_WB))
      then (pure true : SailM Bool)
      else
        if ((((acc.exclusive || acc.atomicop) || acc.acqsc) || acc.acqpc) || acc.relsc)
        then
          (do
            let w__13 ← (if (! aligned) then
                         (do let w__12 ← ConstrainUnpredictableBool
                          Unpredictable.Unpredictable_MISALIGNEDATOMIC
                          pure (! w__12)) else pure false)
            if w__13 then (do let w__14 ← AlignmentFault acc; AArch64_Abort va w__14; pure at0) else
              pure true)
        else
          if aligned then pure (! ispair) else __IMPDEF_boolean "FEAT_LSE2: access is atomic") := by
    intro at0
    split
    · exact lqp_pure true
    · split
      · refine lqp_bind ?_ fun w13 => ?_
        · split
          · exact lqp_bind (LQPLeaf.ArmFull.Functions.ConstrainUnpredictableBool _) fun b => lqp_pure (! b)
          · exact lqp_pure false
        · split
          · exact ⟨fun _ _ _ _ _ _ _ _ h1 _ => by
              obtain ⟨_, _, _, ha⟩ := bind_ok_elim h1
              obtain ⟨_, _, hab, _⟩ := bind_ok_elim ha
              exact (abort_noOk _ _ _ _ _ hab).elim, trivial⟩
          · exact lqp_pure true
      · split
        · exact lqp_pure (! ispair)
        · exact lqp_impdef_lse2
  have hp_tail1 : EventsPrefix s1g t1 := by
    refine ((?_ : PostWalkPair _ _).ok (fun _ => False) s1g s1g t1 t1 () ()
      ⟨UserContentRegsEq.refl _, fun _ _ => rfl, rfl⟩ h1 h1).1
    refine pwp_bind_lqp (lqp_bind (lqp_occLabel 1636) fun l => lqp_undefined_PhysMemRetStatus l) fun
        ms0 =>
      pwp_bind_lqp (lqp_bind (lqp_occLabel 1637) fun l => lqp_choose_bool l) fun at0 =>
      pwp_bind_lqp (hlqp_atomic at0) fun at1 => ?_
    cases at1 with
    | true =>
      refine ⟨fun D' s1' s2' t1' t2' r1' r2' hlow' hb1 hb2 => by
        obtain ⟨ms1', u1', ow1', hb1⟩ := bind_ok_elim hb1
        obtain ⟨ms2', u2', ow2', hb2⟩ := bind_ok_elim hb2
        obtain ⟨hf1', hf2', hp1', hp2', hev', hlow''⟩ :=
          physMemWrite_nonGic_pair ad1 size acc none _ _ (isReleaseAccType_nonTtw hrelAcc _ _ _ _ _)
              hG0 D' s1' s2' u1' u2' ms1' ms2' hlow' ow1' ow2'
        rw [hf1', isFault2_none] at hb1; simp only [Bool.false_eq_true, ↓reduceIte] at hb1
        rw [hf2', isFault2_none] at hb2; simp only [Bool.false_eq_true, ↓reduceIte] at hb2
        obtain ⟨_, rfl⟩ := pure_ok_elim hb1
        obtain ⟨_, rfl⟩ := pure_ok_elim hb2
        exact ⟨hp1', hp2', hev', hlow''⟩⟩
    | false =>
      cases hap : (aligned && ispair) with
      | true =>
        refine pwp_bind_lqp (lqp_assert _ _) fun _ => ?_
        have hhs := memSingle_halfsize_lt_16 hsz
        have hG_hi := hG_off _ hhs.1 hhs.2
        refine pwp_bind_lqp (lqp_bind (lqp_occLabel 1638) fun l => lqp_map _ (lqp_choose_bv l _))
            fun _ =>
          pwp_bind_lqp (lqp_bind (lqp_occLabel 1639) fun l => lqp_map _ (lqp_choose_bv l _)) fun _ =>
          ⟨fun D' s1' s2' t1' t2' r1' r2' hlow' hb1 hb2 => by
            obtain ⟨ms1a, u1a, ow1a, hb1⟩ := bind_ok_elim hb1
            obtain ⟨ms2a, u2a, ow2a, hb2⟩ := bind_ok_elim hb2
            let hs : Nat := Sail.Int.toNatChecked (Int.ediv (↑size) 2)
            let ad_hi : AddressDescriptor :=
                { ad1 with paddress :=
                  { ad1.paddress with address := BitVec.addInt ad1.paddress.address ↑hs } }
            obtain ⟨hf1a, hf2a, hp1a, hp2a, heva, hlowa⟩ :=
              physMemWrite_nonGic_pair ad1 hs acc none _ _
                  (isReleaseAccType_nonTtw hrelAcc _ _ _ _ _) hG0 D' s1' s2' u1a u2a ms1a ms2a hlow'
                      ow1a ow2a
            rw [hf1a, isFault2_none] at hb1; simp only [Bool.false_eq_true, ↓reduceIte] at hb1
            rw [hf2a, isFault2_none] at hb2; simp only [Bool.false_eq_true, ↓reduceIte] at hb2
            obtain ⟨ms1b, u1b, ow1b, hb1⟩ := bind_ok_elim hb1
            obtain ⟨ms2b, u2b, ow2b, hb2⟩ := bind_ok_elim hb2
            obtain ⟨hf1b, hf2b, hp1b, hp2b, hevb, hlowb⟩ :=
              physMemWrite_nonGic_pair ad_hi hs acc none _ _
                  (isReleaseAccType_nonTtw hrelAcc _ _ _ _ _) hG_hi _ u1a u2a u1b u2b ms1b ms2b
                      hlowa ow1b ow2b
            rw [hf1b, isFault2_none] at hb1; simp only [Bool.false_eq_true, ↓reduceIte] at hb1
            rw [hf2b, isFault2_none] at hb2; simp only [Bool.false_eq_true, ↓reduceIte] at hb2
            obtain ⟨_, rfl⟩ := pure_ok_elim hb1
            obtain ⟨_, rfl⟩ := pure_ok_elim hb2
            refine ⟨hp1a.trans hp1b, hp2a.trans hp2b, ?_, ?_⟩
            · rw [eventDelta_concat hp1a hp1b, eventDelta_concat hp2a hp2b, List.map_append,
                  List.map_append, heva, hevb]
            · refine LowEq.mono (fun pa h => ?_) hlowb
              rw [eventDelta_concat hp1a hp1b, contentWrittenBytes_append]
              rcases h with (hD | hW1) | hW2
              · exact .inl hD
              · exact .inr (List.mem_append_left _ hW1)
              · exact .inr (List.mem_append_right _ hW2)⟩
      | false =>
        refine pwp_bind_any ?_ (fun _ _ => pwp_pure () ())
        let rng : IntRange := [0 : Sail.Int.toNatChecked (size -i 1) : 1]i
        let R : Int → (AddressDescriptor × PhysMemRetStatus) →
            (AddressDescriptor × PhysMemRetStatus) → Prop :=
          fun i x y =>
            x.1 = { ad1 with paddress :=
              { ad1.paddress with address := BitVec.addInt ad1.paddress.address i } } ∧
            y.1 = { ad1 with paddress :=
              { ad1.paddress with address := BitVec.addInt ad1.paddress.address i } }
        have hR0 : R rng.start (ad1, ms0) (ad1, ms0) := by
          simp [R, rng, bv_addInt_zero]
        refine pwp_bind_any ?_ (fun _ _ => pwp_pure _ _)
        refine pwp_forIn rng R _ _ (fun i hi x y hR => ?_) (ad1, ms0) (ad1, ms0) hR0
        have hi' : 0 ≤ i ∧ i ≤ ↑(Sail.Int.toNatChecked (size -i 1)) := by
          simpa [rng] using hi.left
        have hi0 : 0 ≤ i := hi'.1
        have hstop := memSingle_stop_lt_16 hsz
        have hi16 : i < 16 := by omega
        have hGi :
            (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb x.1.paddress.address 55 16) ==
            Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false := by
          rw [hR.1]; exact hG_off i hi0 hi16
        have hxy : y.1 = x.1 := hR.2.trans hR.1.symm
        rw [hxy]
        refine ⟨⟨fun D' s1' s2' t1' t2' r1' r2' hlow' hb1 hb2 => by
          obtain ⟨ms1', u1', ow1', hb1⟩ := bind_ok_elim hb1
          obtain ⟨ms2', u2', ow2', hb2⟩ := bind_ok_elim hb2
          obtain ⟨hf1', hf2', hp1', hp2', hev', hlow''⟩ :=
            physMemWrite_nonGic_pair x.1 1 acc none _ _ (isReleaseAccType_nonTtw hrelAcc _ _ _ _ _)
                hGi D' s1' s2' u1' u2' ms1' ms2' hlow' ow1' ow2'
          rw [hf1', isFault2_none] at hb1; simp only [Bool.false_eq_true, ↓reduceIte] at hb1
          rw [hf2', isFault2_none] at hb2; simp only [Bool.false_eq_true, ↓reduceIte] at hb2
          obtain ⟨_, rfl⟩ := pure_ok_elim hb1
          obtain ⟨_, rfl⟩ := pure_ok_elim hb2
          exact ⟨hp1', hp2', hev', hlow''⟩⟩, ?_⟩
        intro D' s1' s2' t1' t2' r1' r2' hlow' hb1 hb2
        obtain ⟨ms1', u1', ow1', ok1'⟩ := bind_ok_elim hb1
        obtain ⟨ms2', u2', ow2', ok2'⟩ := bind_ok_elim hb2
        obtain ⟨hf1', hf2', _, _, _, _⟩ :=
          physMemWrite_nonGic_pair x.1 1 acc none _ _ (isReleaseAccType_nonTtw hrelAcc _ _ _ _ _)
              hGi D' s1' s2' u1' u2' ms1' ms2' hlow' ow1' ow2'
        rw [hf1', isFault2_none] at ok1'; simp only [Bool.false_eq_true, ↓reduceIte] at ok1'
        rw [hf2', isFault2_none] at ok2'; simp only [Bool.false_eq_true, ↓reduceIte] at ok2'
        obtain ⟨rfl, _⟩ := pure_ok_elim ok1'
        obtain ⟨rfl, _⟩ := pure_ok_elim ok2'
        refine ⟨_, _, rfl, rfl, ?_, ?_⟩
        · simp [R, rng, hR.1, bv_addInt_addInt]
        · simp [R, rng, hR.1, bv_addInt_addInt]
  have ⟨hp_walk1, hng1⟩ := translateAddress_nonGicNonExplicit va acc aligned size hel s1e s1g ad1
    hts_e.1.1 hts_e.1.2 hts_e.2.1 hts_e.2.2.1 hts_e.2.2.2 ot1
  have hnon1 := (nonGicNonExplicit_to_dataVATraceV2_nil hng1
    (hrel.ctrl.noGicWalk s1e va acc aligned size ad1 s1g hm1_e (.inl (by assumption)) hel
     (by assumption) ot1)).1
  have hwalkPub : ∀ pa ∈ (eventDelta s1e s1g).flatMap readBytes, ¬ D pa := by
    intro pa hpa
    apply hpub pa
    have hde : eventDelta s1 t1 = eventDelta s1e s1g ++ eventDelta s1g t1 := by
      have : eventDelta s1 t1 = eventDelta s1e t1 := by simp [eventDelta, he1_e]
      rw [this, eventDelta_concat hp_walk1 hp_tail1]
    rw [hde, nonDataReadBytesV2_append]
    exact List.mem_append_left _ (readBytes_subset_nonDataReadBytesV2 hnon1 pa hpa)
  obtain ⟨rfl, hp1w, hp2w, hevw, hlow_g⟩ :=
    translateAddress_lowEq_pair walkLeak_of_tscope D s1e s2e s1g s2g va acc aligned size ad1 ad2
      hts_e hts_e.1.1 hts_e.1.2 hel hlow_e ot1 ot2 hwalkPub
  rw [hnf1] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
  have hfe2 : s2g.regs.FeatureImpl = s1g.regs.FeatureImpl := uc_featureImpl hlow_g.regs
  have hspe2 : Register.SPESampleInFlight.get s2g.regs = Register.SPESampleInFlight.get s1g.regs :=
    uc_speInFlight hlow_g.regs
  obtain ⟨tme2, s2i, otme2, h2⟩ := bind_ok_elim h2
  obtain ⟨rfl, hs2i⟩ := haveTME_false (by rw [featureAt_congr hfe2, featureAt_congr haux_g.1,
                                              featureAt_congr (congrArg Regs.FeatureImpl hr1_e)];
                                              exact hrel.ctrl.tmeOff) otme2; subst s2i
  simp only [Bool.false_eq_true, ↓reduceIte] at h2
  obtain ⟨mte2b, s2j, om2b, h2⟩ := bind_ok_elim h2
  have hmte2b : mte2b = false ∧ s2j = s2g := by
    obtain ⟨mb, u, omb, op⟩ := bind_ok_elim om2b
    obtain ⟨rfl, rfl⟩ := haveMTE2Ext_false (by rw [featureAt_congr hfe2, featureAt_congr haux_g.1,
                                                   featureAt_congr
                                                     (congrArg Regs.FeatureImpl hr1_e)]; exact
                                                     hrel.ctrl.mte2Off) omb
    obtain ⟨rfl, rfl⟩ := pure_ok_elim op; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, hs2j⟩ := hmte2b; subst s2j
  simp only [Bool.false_eq_true, ↓reduceIte] at h2
  obtain ⟨spe2, s2k, ospe2, h2⟩ := bind_ok_elim h2
  obtain ⟨rfl, hs2k⟩ := readReg_speInFlight_false (by rw [hspe2, haux_g.2,
                                                          hr1_e]; exact hrel.ctrl.speNotInFlight)
                                                          ospe2; subst s2k
  simp only [Bool.false_eq_true, ↓reduceIte] at h2
  have htail_res : EventsPrefix s1g t1 ∧ EventsPrefix s2g t2 ∧
      (eventDelta s1g t1).map eraseValue = (eventDelta s2g t2).map eraseValue ∧
      LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1g t1)) t1 t2 := by
    refine (?_ : PostWalkPair _ _).ok D s1g s2g t1 t2 () () hlow_g h1 h2
    refine pwp_bind_lqp (lqp_bind (lqp_occLabel 1636) fun l => lqp_undefined_PhysMemRetStatus l) fun
        ms0 =>
      pwp_bind_lqp (lqp_bind (lqp_occLabel 1637) fun l => lqp_choose_bool l) fun at0 =>
      pwp_bind_lqp (hlqp_atomic at0) fun at1 => ?_
    cases at1 with
    | true =>
      refine ⟨fun D' s1' s2' t1' t2' r1' r2' hlow' hb1 hb2 => by
        obtain ⟨ms1', u1', ow1', hb1⟩ := bind_ok_elim hb1
        obtain ⟨ms2', u2', ow2', hb2⟩ := bind_ok_elim hb2
        obtain ⟨hf1', hf2', hp1', hp2', hev', hlow''⟩ :=
          physMemWrite_nonGic_pair ad1 size acc none _ _ (isReleaseAccType_nonTtw hrelAcc _ _ _ _ _)
              hG0 D' s1' s2' u1' u2' ms1' ms2' hlow' ow1' ow2'
        rw [hf1', isFault2_none] at hb1; simp only [Bool.false_eq_true, ↓reduceIte] at hb1
        rw [hf2', isFault2_none] at hb2; simp only [Bool.false_eq_true, ↓reduceIte] at hb2
        obtain ⟨_, rfl⟩ := pure_ok_elim hb1
        obtain ⟨_, rfl⟩ := pure_ok_elim hb2
        exact ⟨hp1', hp2', hev', hlow''⟩⟩
    | false =>
      cases hap : (aligned && ispair) with
      | true =>
        refine pwp_bind_lqp (lqp_assert _ _) fun _ => ?_
        have hhs := memSingle_halfsize_lt_16 hsz
        have hG_hi := hG_off _ hhs.1 hhs.2
        refine pwp_bind_lqp (lqp_bind (lqp_occLabel 1638) fun l => lqp_map _ (lqp_choose_bv l _))
            fun _ =>
          pwp_bind_lqp (lqp_bind (lqp_occLabel 1639) fun l => lqp_map _ (lqp_choose_bv l _)) fun _ =>
          ⟨fun D' s1' s2' t1' t2' r1' r2' hlow' hb1 hb2 => by
            obtain ⟨ms1a, u1a, ow1a, hb1⟩ := bind_ok_elim hb1
            obtain ⟨ms2a, u2a, ow2a, hb2⟩ := bind_ok_elim hb2
            let hs : Nat := Sail.Int.toNatChecked (Int.ediv (↑size) 2)
            let ad_hi : AddressDescriptor :=
                { ad1 with paddress :=
                  { ad1.paddress with address := BitVec.addInt ad1.paddress.address ↑hs } }
            obtain ⟨hf1a, hf2a, hp1a, hp2a, heva, hlowa⟩ :=
              physMemWrite_nonGic_pair ad1 hs acc none _ _
                  (isReleaseAccType_nonTtw hrelAcc _ _ _ _ _) hG0 D' s1' s2' u1a u2a ms1a ms2a hlow'
                      ow1a ow2a
            rw [hf1a, isFault2_none] at hb1; simp only [Bool.false_eq_true, ↓reduceIte] at hb1
            rw [hf2a, isFault2_none] at hb2; simp only [Bool.false_eq_true, ↓reduceIte] at hb2
            obtain ⟨ms1b, u1b, ow1b, hb1⟩ := bind_ok_elim hb1
            obtain ⟨ms2b, u2b, ow2b, hb2⟩ := bind_ok_elim hb2
            obtain ⟨hf1b, hf2b, hp1b, hp2b, hevb, hlowb⟩ :=
              physMemWrite_nonGic_pair ad_hi hs acc none _ _
                  (isReleaseAccType_nonTtw hrelAcc _ _ _ _ _) hG_hi _ u1a u2a u1b u2b ms1b ms2b
                      hlowa ow1b ow2b
            rw [hf1b, isFault2_none] at hb1; simp only [Bool.false_eq_true, ↓reduceIte] at hb1
            rw [hf2b, isFault2_none] at hb2; simp only [Bool.false_eq_true, ↓reduceIte] at hb2
            obtain ⟨_, rfl⟩ := pure_ok_elim hb1
            obtain ⟨_, rfl⟩ := pure_ok_elim hb2
            refine ⟨hp1a.trans hp1b, hp2a.trans hp2b, ?_, ?_⟩
            · rw [eventDelta_concat hp1a hp1b, eventDelta_concat hp2a hp2b, List.map_append,
                  List.map_append, heva, hevb]
            · refine LowEq.mono (fun pa h => ?_) hlowb
              rw [eventDelta_concat hp1a hp1b, contentWrittenBytes_append]
              rcases h with (hD | hW1) | hW2
              · exact .inl hD
              · exact .inr (List.mem_append_left _ hW1)
              · exact .inr (List.mem_append_right _ hW2)⟩
      | false =>
        refine pwp_bind_any ?_ (fun _ _ => pwp_pure () ())
        let rng : IntRange := [0 : Sail.Int.toNatChecked (size -i 1) : 1]i
        let R : Int → (AddressDescriptor × PhysMemRetStatus) →
            (AddressDescriptor × PhysMemRetStatus) → Prop :=
          fun i x y =>
            x.1 = { ad1 with paddress :=
              { ad1.paddress with address := BitVec.addInt ad1.paddress.address i } } ∧
            y.1 = { ad1 with paddress :=
              { ad1.paddress with address := BitVec.addInt ad1.paddress.address i } }
        have hR0 : R rng.start (ad1, ms0) (ad1, ms0) := by
          simp [R, rng, bv_addInt_zero]
        refine pwp_bind_any ?_ (fun _ _ => pwp_pure _ _)
        refine pwp_forIn rng R _ _ (fun i hi x y hR => ?_) (ad1, ms0) (ad1, ms0) hR0
        have hi' : 0 ≤ i ∧ i ≤ ↑(Sail.Int.toNatChecked (size -i 1)) := by
          simpa [rng] using hi.left
        have hi0 : 0 ≤ i := hi'.1
        have hstop := memSingle_stop_lt_16 hsz
        have hi16 : i < 16 := by omega
        have hGi :
            (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb x.1.paddress.address 55 16) ==
            Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false := by
          rw [hR.1]; exact hG_off i hi0 hi16
        have hxy : y.1 = x.1 := hR.2.trans hR.1.symm
        rw [hxy]
        refine ⟨⟨fun D' s1' s2' t1' t2' r1' r2' hlow' hb1 hb2 => by
          obtain ⟨ms1', u1', ow1', hb1⟩ := bind_ok_elim hb1
          obtain ⟨ms2', u2', ow2', hb2⟩ := bind_ok_elim hb2
          obtain ⟨hf1', hf2', hp1', hp2', hev', hlow''⟩ :=
            physMemWrite_nonGic_pair x.1 1 acc none _ _ (isReleaseAccType_nonTtw hrelAcc _ _ _ _ _)
                hGi D' s1' s2' u1' u2' ms1' ms2' hlow' ow1' ow2'
          rw [hf1', isFault2_none] at hb1; simp only [Bool.false_eq_true, ↓reduceIte] at hb1
          rw [hf2', isFault2_none] at hb2; simp only [Bool.false_eq_true, ↓reduceIte] at hb2
          obtain ⟨_, rfl⟩ := pure_ok_elim hb1
          obtain ⟨_, rfl⟩ := pure_ok_elim hb2
          exact ⟨hp1', hp2', hev', hlow''⟩⟩, ?_⟩
        intro D' s1' s2' t1' t2' r1' r2' hlow' hb1 hb2
        obtain ⟨ms1', u1', ow1', ok1'⟩ := bind_ok_elim hb1
        obtain ⟨ms2', u2', ow2', ok2'⟩ := bind_ok_elim hb2
        obtain ⟨hf1', hf2', _, _, _, _⟩ :=
          physMemWrite_nonGic_pair x.1 1 acc none _ _ (isReleaseAccType_nonTtw hrelAcc _ _ _ _ _)
              hGi D' s1' s2' u1' u2' ms1' ms2' hlow' ow1' ow2'
        rw [hf1', isFault2_none] at ok1'; simp only [Bool.false_eq_true, ↓reduceIte] at ok1'
        rw [hf2', isFault2_none] at ok2'; simp only [Bool.false_eq_true, ↓reduceIte] at ok2'
        obtain ⟨rfl, _⟩ := pure_ok_elim ok1'
        obtain ⟨rfl, _⟩ := pure_ok_elim ok2'
        refine ⟨_, _, rfl, rfl, ?_, ?_⟩
        · simp [R, rng, hR.1, bv_addInt_addInt]
        · simp [R, rng, hR.1, bv_addInt_addInt]
  obtain ⟨hp1t, hp2t, hevt, hlow_t⟩ := htail_res
  refine ⟨(EventsPrefix.of_eq he1_e).trans (hp1w.trans hp1t),
    (EventsPrefix.of_eq he2_e).trans (hp2w.trans hp2t), ?_, ?_⟩
  · have hd1 : eventDelta s1 t1 = eventDelta s1e s1g ++ eventDelta s1g t1 := by
      have : eventDelta s1 t1 = eventDelta s1e t1 := by simp [eventDelta, he1_e]
      rw [this, eventDelta_concat hp1w hp1t]
    have hd2 : eventDelta s2 t2 = eventDelta s2e s2g ++ eventDelta s2g t2 := by
      have : eventDelta s2 t2 = eventDelta s2e t2 := by simp [eventDelta, he2_e]
      rw [this, eventDelta_concat hp2w hp2t]
    rw [hd1, hd2, List.map_append, List.map_append, hevw, hevt]
  · refine LowEq.mono (fun pa h => ?_) hlow_t
    have hd1 : eventDelta s1 t1 = eventDelta s1e s1g ++ eventDelta s1g t1 := by
      have : eventDelta s1 t1 = eventDelta s1e t1 := by simp [eventDelta, he1_e]
      rw [this, eventDelta_concat hp1w hp1t]
    rw [hd1, contentWrittenBytes_append]
    rcases h with hD | hW
    · exact .inl hD
    · exact .inr (List.mem_append_right _ hW)

/-! ## 7. Paired `MemAtomic` -/

/-- Paired soundness for `MemAtomic` under `DataMemRelease` and equal per-call `dataVATraceV2`. -/
theorem ite_memWrite_info (cond : Bool) (m : SailM Unit) (s t : State)
    (h : (if cond then m else pure ()) s = .ok () t)
    (hm : cond = true → m s = .ok () t → EventsPrefix s t ∧ t.regs = s.regs ∧
     (dataVATraceV2 (eventDelta s t)).length = 1) :
    EventsPrefix s t ∧ t.regs = s.regs ∧
      (cond = true → (dataVATraceV2 (eventDelta s t)).length = 1) ∧
      (cond = false → eventDelta s t = []) := by
  cases cond with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, rfl⟩ := pure_ok_elim h
    exact ⟨EventsPrefix.refl _, rfl, (fun hc => by cases hc), (fun _ => by simp [eventDelta])⟩
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨hp, hr, hlen⟩ := hm rfl h
    exact ⟨hp, hr, (fun _ => hlen), (fun hc => by cases hc)⟩

private theorem ite_cond_eq_of_info (c1 c2 : Bool)
    (m1 m2 : SailM Unit) (s1 s2 t1 t2 : State)
    (h1 : (if c1 then m1 else pure ()) s1 = .ok () t1)
    (h2 : (if c2 then m2 else pure ()) s2 = .ok () t2)
    (hi1 : (c1 = true → (dataVATraceV2 (eventDelta s1 t1)).length = 1) ∧
     (c1 = false → eventDelta s1 t1 = []))
    (hi2 : (c2 = true → (dataVATraceV2 (eventDelta s2 t2)).length = 1) ∧
     (c2 = false → eventDelta s2 t2 = []))
    (hva : dataVATraceV2 (eventDelta s1 t1) = dataVATraceV2 (eventDelta s2 t2)) :
    (s1 = t1 ∧ s2 = t2) ∨ (m1 s1 = .ok () t1 ∧ m2 s2 = .ok () t2) := by
  cases c1 <;> cases c2
  · simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
    obtain ⟨_, rfl⟩ := pure_ok_elim h1
    obtain ⟨_, rfl⟩ := pure_ok_elim h2
    exact .inl ⟨rfl, rfl⟩
  · have hlen := congrArg List.length hva
    rw [hi1.2 rfl, hi2.1 rfl] at hlen; simp [dataVATraceV2] at hlen
  · have hlen := congrArg List.length hva
    rw [hi1.1 rfl, hi2.2 rfl] at hlen; simp [dataVATraceV2] at hlen
  · simp only [↓reduceIte] at h1 h2
    exact .inr ⟨h1, h2⟩

theorem memAtomic_pair {k : Nat}
    (va : BitVec 64) (cmp1 op1 cmp2 op2 : BitVec k) (acc : AccessDescriptor)
    (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc)
    (D : Nat → Prop) (s1 s2 t1 t2 : State) (v1 v2 : BitVec k)
    (hrel : DataMemRelease s1) (hlow : LowEq D s1 s2)
    (h1 : MemAtomic va cmp1 op1 acc s1 = .ok v1 t1)
    (h2 : MemAtomic va cmp2 op2 acc s2 = .ok v2 t2)
    (hpub : ∀ pa ∈ nonDataReadBytesV2 (eventDelta s1 t1), ¬ D pa)
    (hva : dataVATraceV2 (eventDelta s1 t1) = dataVATraceV2 (eventDelta s2 t2)) :
    EventsPrefix s1 t1 ∧ EventsPrefix s2 t2 ∧
      (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2 := by
  unfold MemAtomic at h1 h2
  -- 1. asserts & init
  obtain ⟨_, s1a, oa1, h1⟩ := bind_ok_elim h1
  obtain ⟨_, s2a, oa2, h2⟩ := bind_ok_elim h2
  obtain ⟨_, hs1a⟩ := assert_ok_elim _ _ oa1
  obtain ⟨_, hs2a⟩ := assert_ok_elim _ _ oa2
  subst s1a; subst s2a
  obtain ⟨_, s1a, oa1, h1⟩ := bind_ok_elim h1
  obtain ⟨_, s2a, oa2, h2⟩ := bind_ok_elim h2
  obtain ⟨_, hs1a⟩ := assert_ok_elim _ _ oa1
  obtain ⟨_, hs2a⟩ := assert_ok_elim _ _ oa2
  subst s1a; subst s2a
  obtain ⟨_, s1b, ou1, h1⟩ := bind_ok_elim h1
  obtain ⟨_, s2b, ou2, h2⟩ := bind_ok_elim h2
  have hlqp_ov : LowEqPureAction
      (do (Sail.BitVec.castWidth) <$>
       (undefined_bitvector_at (← occLabel 1654) (Sail.Int.toNatChecked (Sail.BitVec.length op1))) :
           SailM (BitVec k)) :=
    lqp_bind (lqp_occLabel 1654) fun l => lqp_map _ (lqp_choose_bv l _)
  obtain ⟨_, he1b, he2b, hr1b, hr2b, hm1b, hm2b, hlow_b⟩ :=
    hlqp_ov.ok D s1 s2 s1b s2b _ _ hlow ou1 ou2
  obtain ⟨_, s1c, ou1c, h1⟩ := bind_ok_elim h1
  obtain ⟨_, s2c, ou2c, h2⟩ := bind_ok_elim h2
  have hlqp_nv : LowEqPureAction
      (do (Sail.BitVec.castWidth) <$>
       (undefined_bitvector_at (← occLabel 1655) (Sail.Int.toNatChecked (Sail.BitVec.length op1))) :
           SailM (BitVec k)) :=
    lqp_bind (lqp_occLabel 1655) fun l => lqp_map _ (lqp_choose_bv l _)
  obtain ⟨_, he1c, he2c, hr1c, hr2c, hm1c, hm2c, hlow_c⟩ :=
    hlqp_nv.ok D s1b s2b s1c s2c _ _ hlow_b ou1c ou2c
  -- 2. HaveMTE2Ext && acc.tagchecked = false
  have hr1_c : s1c.regs = s1.regs := hr1c.trans hr1b
  have hm1_c : s1c.mem = s1.mem := hm1c.trans hm1b
  have he1_c : s1c.events = s1.events := he1c.trans he1b
  have he2_c : s2c.events = s2.events := he2c.trans he2b
  obtain ⟨mte1, s1d, om1, h1⟩ := bind_ok_elim h1
  obtain ⟨mte2, s2d, om2, h2⟩ := bind_ok_elim h2
  have hlqp_mte : LowEqPureAction (do pure ((← HaveMTE2Ext ()) && acc.tagchecked)) :=
    lqp_bind (LQPLeaf.ArmFull.Functions.HaveMTE2Ext ()) fun b => lqp_pure (b && acc.tagchecked)
  obtain ⟨rfl, he1d, he2d, hr1d, hr2d, hm1d, hm2d, hlow_d⟩ :=
    hlqp_mte.ok D s1c s2c s1d s2d mte1 mte2 hlow_c om1 om2
  have hmte1_f : mte1 = false := by
    obtain ⟨mb, u, omb, op⟩ := bind_ok_elim om1
    obtain ⟨rfl, rfl⟩ := haveMTE2Ext_false (by rw [hr1_c]; exact hrel.ctrl.mte2Off) omb
    obtain ⟨rfl, _⟩ := pure_ok_elim op; rfl
  subst hmte1_f
  simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
  obtain ⟨acc1', s1d', oa1', h1⟩ := bind_ok_elim h1
  obtain ⟨acc2', s2d', oa2', h2⟩ := bind_ok_elim h2
  obtain ⟨ha1', hs1d'⟩ := pure_ok_elim oa1'
  obtain ⟨ha2', hs2d'⟩ := pure_ok_elim oa2'
  subst acc1'; subst acc2'; subst s1d'; subst s2d'
  -- 3. Unaligned access faults check
  obtain ⟨w4_1, s1d2, ow4_1, h1⟩ := bind_ok_elim h1
  obtain ⟨w4_2, s2d2, ow4_2, h2⟩ := bind_ok_elim h2
  have hlqp_uaf : LowEqPureAction
      (if (!IsAligned__1 va (Sail.Int.toNatChecked (Int.ediv (Sail.BitVec.length op1) 8))) then
       AArch64_UnalignedAccessFaults acc va
           (Sail.Int.toNatChecked (Int.ediv (Sail.BitVec.length op1) 8)) else pure false) :=
    by
    split
    · exact LQPLeaf.ArmFull.Functions.AArch64_UnalignedAccessFaults _ _ _
    · exact lqp_pure false
  obtain ⟨rfl, he1d2, he2d2, hr1d2, _, hm1d2, _, hlow_d2⟩ :=
    hlqp_uaf.ok D s1d s2d s1d2 s2d2 w4_1 w4_2 hlow_d ow4_1 ow4_2
  cases w4_1 with
  | true =>
    simp only [↓reduceIte] at h1
    obtain ⟨_, _, h1, _⟩ := bind_ok_elim h1
    obtain ⟨_, _, _, hab⟩ := bind_ok_elim h1
    exact (abort_noOk _ _ _ _ _ hab).elim
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
    have hr1d : s1d2.regs = s1c.regs := hr1d2.trans hr1d
    have hm1d : s1d2.mem = s1c.mem := hm1d2.trans hm1d
    have he1d : s1d2.events = s1c.events := he1d2.trans he1d
    have he2d : s2d2.events = s2c.events := he2d2.trans he2d
    -- 4. AArch64_TranslateAddress
    obtain ⟨ad1, s1g, ot1, h1⟩ := bind_ok_elim h1
    obtain ⟨ad2, s2g, ot2, h2⟩ := bind_ok_elim h2
    have hr1_d : s1d2.regs = s1.regs := hr1d.trans hr1_c
    have hm1_d : s1d2.mem = s1.mem := hm1d.trans hm1_c
    have he1_d : s1d2.events = s1.events := he1d.trans he1_c
    have he2_d : s2d2.events = s2.events := he2d.trans he2_c
    have hts_d : TScope s1d2 := tscope_of_regs_eq (dataMemRelease_tscope hrel) hr1_d
    have haux_g := translateAddress_preservesReleaseCtrl va acc (IsAligned__1 va _) _ ot1
    -- Fault check on s1g
    have hnf1 : IsFault ad1 = false := by
      cases hf : IsFault ad1 with
      | false => rfl
      | true =>
        rw [hf] at h1; simp only [↓reduceIte] at h1
        obtain ⟨_, _, hab, _⟩ := bind_ok_elim h1
        exact (abort_noOk _ _ _ _ _ hab).elim
    rw [hnf1] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
    -- MTE2 check (false) on s1g
    obtain ⟨m1b, s1i, om1b, h1⟩ := bind_ok_elim h1
    have hm1b : m1b = false ∧ s1i = s1g := by
      obtain ⟨mb, u, omb, op⟩ := bind_ok_elim om1b
      obtain ⟨rfl, rfl⟩ := haveMTE2Ext_false (by rw [featureAt_congr haux_g.1,
                                                     featureAt_congr
                                                       (congrArg Regs.FeatureImpl hr1_d)]; exact
                                                       hrel.ctrl.mte2Off) omb
      obtain ⟨b, u', op1, op2⟩ := bind_ok_elim op
      obtain ⟨rfl, rfl⟩ := pure_ok_elim op1
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at op2
      obtain ⟨rfl, rfl⟩ := pure_ok_elim op2; exact ⟨rfl, rfl⟩
    obtain ⟨rfl, hs1i⟩ := hm1b; subst s1i
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    -- undefined_PhysMemRetStatus + assert + PhysMemRead on s1g
    obtain ⟨ms0_1, s1j, oms1, h1⟩ := bind_ok_elim h1
    obtain ⟨_, s1j', oas1, h1⟩ := bind_ok_elim h1
    obtain ⟨_, hs1j'⟩ := assert_ok_elim _ _ oas1; subst s1j'
    obtain ⟨r1, s1k, or1m, h1⟩ := bind_ok_elim h1
    have hG0 :
        (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad1.paddress.address 55 16) ==
        Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false := by
      simpa [bv_addInt_zero] using hrel.ctrl.noGicTrans s1d2 va acc _ _ ad1 s1g hm1_d (.inl (by assumption)) hel (by assumption) ot1 (by assumption) 0 (by omega) (by omega)
    have hU0 :
        (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad1.paddress.address 55 16) ==
        Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false := by
      simpa [bv_addInt_zero] using hrel.ctrl.noUartTrans s1d2 va acc _ _ ad1 s1g hm1_d (.inl (by assumption)) hel (by assumption) ot1 (by assumption) 0 (by omega) (by omega)
    have hlqp_ms : LowEqPureAction (do undefined_PhysMemRetStatus (← occLabel 1656) ()) :=
      lqp_bind (lqp_occLabel 1656) fun l => lqp_undefined_PhysMemRetStatus l
    obtain ⟨_, he1j, _, hr1j, _, _, _, _⟩ :=
      hlqp_ms.ok (fun _ => False) s1g s1g s1j s1j ms0_1 ms0_1 ⟨UserContentRegsEq.refl _, fun _ _ => rfl, rfl⟩ oms1 oms1
    -- Unpack PhysMemRead on s1j
    simp only [Functor.map, EStateM.map] at or1m
    cases or1 : PhysMemRead ad1 (Sail.Int.toNatChecked (Int.ediv (Sail.BitVec.length op1) 8)) acc
        none s1j with
    | error e u => rw [or1] at or1m; cases or1m
    | ok pr1 s1k' =>
      rw [or1] at or1m; cases or1m
      obtain ⟨hpr1f, _, hp1_rd, _, _, _⟩ :=
        physMemRead_nonGic_pair ad1 _ acc none hG0 (fun _ => False) s1j s1j s1k s1k pr1 pr1
          ⟨UserContentRegsEq.refl _, fun _ _ => rfl, rfl⟩ or1 or1
      have hr1_rd : s1k.regs = s1j.regs := physMemRead_nonGic_preserves_regs ad1 _ acc none hG0 or1
      dsimp only at h1
      rw [hpr1f, isFault2_none] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      -- BigEndian
      obtain ⟨be1, s1l, obe1, h1⟩ := bind_ok_elim h1
      obtain ⟨_, he1l, _, hr1l, _, _, _, _⟩ :=
        (LQPLeaf.ArmFull.Functions.BigEndian acc.acctype).ok
            (fun _ => False) s1k s1k s1l s1l be1 be1
          ⟨UserContentRegsEq.refl _, fun _ _ => rfl, rfl⟩ obe1 obe1
      -- HaveMTEStoreOnlyExt = false
      obtain ⟨mso1, s1m, omso1, h1⟩ := bind_ok_elim h1
      have hmso1 : mso1 = false ∧ s1m = s1l := by
        obtain ⟨b, u, ob, op⟩ := bind_ok_elim omso1
        obtain ⟨rfl, rfl⟩ := haveMTEStoreOnlyExt_false
          (by rw [featureAt_congr (congrArg Regs.FeatureImpl hr1l),
                  featureAt_congr (congrArg Regs.FeatureImpl hr1_rd), featureAt_congr
                    (congrArg Regs.FeatureImpl hr1j), featureAt_congr haux_g.1, featureAt_congr
                      (congrArg Regs.FeatureImpl hr1_d)]; exact hrel.ctrl.mteStoreOnlyOff) ob
        simp only [Bool.false_eq_true, ↓reduceIte] at op
        obtain ⟨rfl, rfl⟩ := pure_ok_elim op; exact ⟨rfl, rfl⟩
      obtain ⟨hmso1_f, hs1m⟩ := hmso1
      subst s1m; subst hmso1_f; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      obtain ⟨acc1'', s1m', oac1, h1⟩ := bind_ok_elim h1
      obtain ⟨hacc1'', hs1m'⟩ := pure_ok_elim oac1; subst acc1''; subst s1m'
      -- Conditional PhysMemWrite on s1l
      obtain ⟨s1n, ow1, h1⟩ := jp_ite_unit_ok_elim h1
      -- Compute EventsPrefix s1l t1 and exact write-event delta on s1
      have hwrite1_info := ite_memWrite_info _ _ s1l s1n ow1 fun _ ow1 => by
        obtain ⟨be1w, u1w, obe1w, ow1⟩ := bind_ok_elim ow1
        obtain ⟨_, he1w, _, hr1w, _, _, _, _⟩ :=
          (LQPLeaf.ArmFull.Functions.BigEndian acc.acctype).ok
              (fun _ => False) s1l s1l u1w u1w be1w be1w
            ⟨UserContentRegsEq.refl _, fun _ _ => rfl, rfl⟩ obe1w obe1w
        obtain ⟨ms1w, u1w', opw1, ow1⟩ := bind_ok_elim ow1
        have hG' : ∀ n : Nat, ((n == 4) &&
            (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad1.paddress.address
              (Sail.Int.toNatChecked (((Sail.BitVec.length ad1.paddress.address) -i 1))) 16) ==
            Sail.BitVec.castWidth (m := 40) (ZeroExtend1
              (m := (Sail.Int.toNatChecked ((((56 -i 1) -i 16) +i 1)))) GIC_BASE))) = false := fun n
              => by
          change ((n == 4) && (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad1.paddress.address 55 16) ==
            Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE))) = false
          rw [hG0, Bool.and_false]
        have hU' : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad1.paddress.address
            (Sail.Int.toNatChecked (((Sail.BitVec.length ad1.paddress.address) -i 1))) 16) ==
            Sail.BitVec.castWidth (m := 40) (ZeroExtend1
              (m := (Sail.Int.toNatChecked ((((56 -i 1) -i 16) +i 1)))) UART_BASE)) = false := by
          change (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad1.paddress.address 55
                                                   16) ==
            Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false
          exact hU0
        unfold PhysMemWrite at opw1; dsimp +zeta only at opw1
        rw [hG', hU'] at opw1; simp only [Bool.false_eq_true, ↓reduceIte] at opw1
        obtain ⟨w1, _, osw1, op1w⟩ := bind_ok_elim opw1
        obtain ⟨rfl, rfl⟩ := pure_ok_elim op1w
        change (PreSail.sail_mem_write _ : SailM _) u1w = .ok w1 _ at osw1
        rw [Mem.Store.sailMemWrite_run _ _ rfl u1w] at osw1
        cases osw1
        rw [isFault2_none] at ow1; simp only [Bool.false_eq_true, ↓reduceIte] at ow1
        obtain ⟨_, rfl⟩ := pure_ok_elim ow1
        refine ⟨EventsPrefix.of_append (by simp [he1w]; rfl), hr1w, ?_⟩
        rw [eventDelta_of_append (by simp [he1w]; rfl)]
        exact isReleaseAccType_write_dataVATraceV2 hrelAcc none _ _ _ _
      have ht1_eq : t1 = s1n := by
        obtain ⟨sp, u, osp, h1⟩ := bind_ok_elim h1
        obtain ⟨rfl, rfl⟩ := readReg_speInFlight_false
          (by rw [hwrite1_info.2.1, hr1l, hr1_rd, hr1j, haux_g.2,
                  hr1_d]; exact hrel.ctrl.speNotInFlight) osp
        simp only [Bind.bind, EStateM.bind, Pure.pure] at h1
        rw [osp] at h1
        simp only [Bool.false_eq_true, ↓reduceIte] at h1
        injection h1 with _ ht; exact ht.symm
      subst t1
      -- Now we have EventsPrefix s1g s1n, so we can restrict hpub to the walk s1d → s1g!
      have hp1_post : EventsPrefix s1g s1n :=
        (EventsPrefix.of_eq he1j).trans
            (hp1_rd.trans ((EventsPrefix.of_eq he1l).trans hwrite1_info.1))
      have ⟨hp_walk1, hng1⟩ := translateAddress_nonGicNonExplicit va acc (IsAligned__1 va _) _ hel
          s1d2 s1g ad1
        hts_d.1.1 hts_d.1.2 hts_d.2.1 hts_d.2.2.1 hts_d.2.2.2 ot1
      have hnon1 := (nonGicNonExplicit_to_dataVATraceV2_nil hng1
        (hrel.ctrl.noGicWalk s1d2 va acc (IsAligned__1 va _) _ ad1 s1g hm1_d (.inl (by assumption))
         hel (by assumption) ot1)).1
      have hwalkPub : ∀ pa ∈ (eventDelta s1d2 s1g).flatMap readBytes, ¬ D pa := by
        intro pa hpa
        apply hpub pa
        have hde : eventDelta s1 s1n = eventDelta s1d2 s1g ++ eventDelta s1g s1n := by
          have : eventDelta s1 s1n = eventDelta s1d2 s1n := by simp [eventDelta, he1_d]
          rw [this, eventDelta_concat hp_walk1 hp1_post]
        rw [hde, nonDataReadBytesV2_append]
        exact List.mem_append_left _ (readBytes_subset_nonDataReadBytesV2 hnon1 pa hpa)
      -- Discharge paired AArch64_TranslateAddress!
      obtain ⟨rfl, hp1w, hp2w, hevw, hlow_g⟩ :=
        translateAddress_lowEq_pair walkLeak_of_tscope D s1d2 s2d2 s1g s2g va acc
            (IsAligned__1 va _) _ ad1 ad2
          hts_d hts_d.1.1 hts_d.1.2 hel hlow_d2 ot1 ot2 hwalkPub
      -- Step s2g through Fault, MTE2, undefined_PhysMemRetStatus, assert, PhysMemRead, BigEndian,
      -- MTEStoreOnly
      rw [hnf1] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
      have hfe2 : s2g.regs.FeatureImpl = s1g.regs.FeatureImpl := uc_featureImpl hlow_g.regs
      have hspe2 : Register.SPESampleInFlight.get s2g.regs = Register.SPESampleInFlight.get s1g.regs
          :=
        uc_speInFlight hlow_g.regs
      obtain ⟨m2b, s2i, om2b, h2⟩ := bind_ok_elim h2
      have hm2b : m2b = false ∧ s2i = s2g := by
        obtain ⟨mb, u, omb, op⟩ := bind_ok_elim om2b
        obtain ⟨rfl, rfl⟩ := haveMTE2Ext_false (by rw [featureAt_congr hfe2,
                                                       featureAt_congr haux_g.1, featureAt_congr
                                                         (congrArg Regs.FeatureImpl hr1_d)]; exact
                                                         hrel.ctrl.mte2Off) omb
        obtain ⟨b, u', op1, op2⟩ := bind_ok_elim op
        obtain ⟨rfl, rfl⟩ := pure_ok_elim op1
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at op2
        obtain ⟨rfl, rfl⟩ := pure_ok_elim op2; exact ⟨rfl, rfl⟩
      obtain ⟨rfl, hs2i⟩ := hm2b; subst s2i
      simp only [Bool.false_eq_true, ↓reduceIte] at h2
      obtain ⟨ms0_2, s2j, oms2, h2⟩ := bind_ok_elim h2
      obtain ⟨_, he1j', he2j, _, hr2j, _, _, hlow_j⟩ :=
        hlqp_ms.ok D s1g s2g s1j s2j ms0_1 ms0_2 hlow_g oms1 oms2
      obtain ⟨_, s2j', oas2, h2⟩ := bind_ok_elim h2
      obtain ⟨_, hs2j'⟩ := assert_ok_elim _ _ oas2; subst s2j'
      obtain ⟨r2, s2k, or2m, h2⟩ := bind_ok_elim h2
      simp only [Functor.map, EStateM.map] at or2m
      cases or2 : PhysMemRead ad1 (Sail.Int.toNatChecked (Int.ediv (Sail.BitVec.length op2) 8)) acc
          none s2j with
      | error e u => rw [or2] at or2m; cases or2m
      | ok pr2 s2k' =>
        rw [or2] at or2m; cases or2m
        obtain ⟨_, hpr2f, hp1_rd', hp2_rd, hev_rd, hlow_k⟩ :=
          physMemRead_nonGic_pair ad1 _ acc none hG0 D s1j s2j s1k s2k pr1 pr2 hlow_j or1 or2
        dsimp only at h2
        rw [hpr2f, isFault2_none] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
        obtain ⟨be2, s2l, obe2, h2⟩ := bind_ok_elim h2
        obtain ⟨rfl, _, he2l, _, hr2l, _, _, hlow_l⟩ :=
          (LQPLeaf.ArmFull.Functions.BigEndian acc.acctype).ok D s1k s2k s1l s2l be1 be2 hlow_k obe1
              obe2
        have hfe2l : s2l.regs.FeatureImpl = s1l.regs.FeatureImpl := uc_featureImpl hlow_l.regs
        have hspe2l : Register.SPESampleInFlight.get s2l.regs = Register.SPESampleInFlight.get
            s1l.regs :=
          uc_speInFlight hlow_l.regs
        obtain ⟨mso2, s2m, omso2, h2⟩ := bind_ok_elim h2
        have hmso2 : mso2 = false ∧ s2m = s2l := by
          obtain ⟨b, u, ob, op⟩ := bind_ok_elim omso2
          obtain ⟨rfl, rfl⟩ := haveMTEStoreOnlyExt_false
            (by rw [featureAt_congr hfe2l, featureAt_congr (congrArg Regs.FeatureImpl hr1l),
                    featureAt_congr (congrArg Regs.FeatureImpl hr1_rd), featureAt_congr
                      (congrArg Regs.FeatureImpl hr1j), featureAt_congr haux_g.1, featureAt_congr
                        (congrArg Regs.FeatureImpl hr1_d)]; exact hrel.ctrl.mteStoreOnlyOff) ob
          simp only [Bool.false_eq_true, ↓reduceIte] at op
          obtain ⟨rfl, rfl⟩ := pure_ok_elim op; exact ⟨rfl, rfl⟩
        obtain ⟨hmso2_f, hs2m⟩ := hmso2
        subst s2m; subst hmso2_f; simp only [Bool.false_eq_true, ↓reduceIte] at h2
        obtain ⟨acc2'', s2m', oac2, h2⟩ := bind_ok_elim h2
        obtain ⟨hacc2'', hs2m'⟩ := pure_ok_elim oac2; subst acc2''; subst s2m'
        obtain ⟨s2n, ow2, h2⟩ := jp_ite_unit_ok_elim h2
        -- Same write-info for s2l → s2n
        have hwrite2_info := ite_memWrite_info _ _ s2l s2n ow2 fun _ ow2 => by
          obtain ⟨be2w, u2w, obe2w, ow2⟩ := bind_ok_elim ow2
          obtain ⟨_, he2w, _, hr2w, _, _, _, _⟩ :=
            (LQPLeaf.ArmFull.Functions.BigEndian acc.acctype).ok
                (fun _ => False) s2l s2l u2w u2w be2w be2w
              ⟨UserContentRegsEq.refl _, fun _ _ => rfl, rfl⟩ obe2w obe2w
          obtain ⟨ms2w, u2w', opw2, ow2⟩ := bind_ok_elim ow2
          have hG' : ∀ n : Nat, ((n == 4) &&
              (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad1.paddress.address
                (Sail.Int.toNatChecked (((Sail.BitVec.length ad1.paddress.address) -i 1))) 16) ==
              Sail.BitVec.castWidth (m := 40) (ZeroExtend1
                (m := (Sail.Int.toNatChecked ((((56 -i 1) -i 16) +i 1)))) GIC_BASE))) = false := fun
                n => by
            change ((n == 4) && (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad1.paddress.address 55 16) ==
              Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE))) = false
            rw [hG0, Bool.and_false]
          have hU' : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad1.paddress.address
              (Sail.Int.toNatChecked (((Sail.BitVec.length ad1.paddress.address) -i 1))) 16) ==
              Sail.BitVec.castWidth (m := 40) (ZeroExtend1
                (m := (Sail.Int.toNatChecked ((((56 -i 1) -i 16) +i 1)))) UART_BASE)) = false := by
            change (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad1.paddress.address 55
                                                     16) ==
              Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false
            exact hU0
          unfold PhysMemWrite at opw2; dsimp +zeta only at opw2
          rw [hG', hU'] at opw2; simp only [Bool.false_eq_true, ↓reduceIte] at opw2
          obtain ⟨w2, _, osw2, op2w⟩ := bind_ok_elim opw2
          obtain ⟨rfl, rfl⟩ := pure_ok_elim op2w
          change (PreSail.sail_mem_write _ : SailM _) u2w = .ok w2 _ at osw2
          rw [Mem.Store.sailMemWrite_run _ _ rfl u2w] at osw2
          cases osw2
          rw [isFault2_none] at ow2; simp only [Bool.false_eq_true, ↓reduceIte] at ow2
          obtain ⟨_, rfl⟩ := pure_ok_elim ow2
          refine ⟨EventsPrefix.of_append (by simp [he2w]; rfl), hr2w, ?_⟩
          rw [eventDelta_of_append (by simp [he2w]; rfl)]
          exact isReleaseAccType_write_dataVATraceV2 hrelAcc none _ _ _ _
        -- SPE tail on s2n
        have ht2_eq : t2 = s2n := by
          obtain ⟨sp, u, osp, h2⟩ := bind_ok_elim h2
          obtain ⟨rfl, rfl⟩ := readReg_speInFlight_false
            (by rw [hwrite2_info.2.1, hspe2l, hr1l, hr1_rd, hr1j, haux_g.2,
                    hr1_d]; exact hrel.ctrl.speNotInFlight) osp
          simp only [Bind.bind, EStateM.bind, Pure.pure] at h2
          rw [osp] at h2
          simp only [Bool.false_eq_true, ↓reduceIte] at h2
          injection h2 with _ ht; exact ht.symm
        subst t2
        -- Split eventDelta s1 s1n and eventDelta s2 s2n into walk ++ read ++ write
        have hd1_full : eventDelta s1 s1n = eventDelta s1d2 s1g ++ eventDelta s1j s1k ++ eventDelta
            s1l s1n :=
          by
          have h1e : eventDelta s1 s1n = eventDelta s1d2 s1n := by simp [eventDelta, he1_d]
          have h1j : eventDelta s1g s1k = eventDelta s1j s1k := by simp [eventDelta, he1j]
          have h1l : eventDelta s1k s1n = eventDelta s1l s1n := by simp [eventDelta, he1l]
          rw [h1e,
              eventDelta_concat hp1w
                  ((EventsPrefix.of_eq he1j).trans
                   (hp1_rd.trans ((EventsPrefix.of_eq he1l).trans hwrite1_info.1))),
              eventDelta_concat ((EventsPrefix.of_eq he1j).trans hp1_rd)
                  ((EventsPrefix.of_eq he1l).trans hwrite1_info.1),
              h1j, h1l, List.append_assoc]
        have hd2_full : eventDelta s2 s2n = eventDelta s2d2 s2g ++ eventDelta s2j s2k ++ eventDelta
            s2l s2n :=
          by
          have h2e : eventDelta s2 s2n = eventDelta s2d2 s2n := by simp [eventDelta, he2_d]
          have h2j : eventDelta s2g s2k = eventDelta s2j s2k := by simp [eventDelta, he2j]
          have h2l : eventDelta s2k s2n = eventDelta s2l s2n := by simp [eventDelta, he2l]
          rw [h2e,
              eventDelta_concat hp2w
                  ((EventsPrefix.of_eq he2j).trans
                   (hp2_rd.trans ((EventsPrefix.of_eq he2l).trans hwrite2_info.1))),
              eventDelta_concat ((EventsPrefix.of_eq he2j).trans hp2_rd)
                  ((EventsPrefix.of_eq he2l).trans hwrite2_info.1),
              h2j, h2l, List.append_assoc]
        -- Deduce cmpfail1 = cmpfail2 from hva!
        have hva_w : dataVATraceV2 (eventDelta s1l s1n) = dataVATraceV2 (eventDelta s2l s2n) := by
          rw [hd1_full, hd2_full, dataVATraceV2_append, dataVATraceV2_append,
              dataVATraceV2_append, dataVATraceV2_append,
              dataVATraceV2_eq_of_eraseValue_eq hevw, dataVATraceV2_eq_of_eraseValue_eq
                  hev_rd] at hva
          exact List.append_cancel_left hva
        have hpwp_wr : EventsPrefix s1l s1n ∧ EventsPrefix s2l s2n ∧
            (eventDelta s1l s1n).map eraseValue = (eventDelta s2l s2n).map eraseValue ∧
            LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1l s1n)) s1n s2n := by
          rcases ite_cond_eq_of_info _ _ _ _ s1l s2l s1n s2n ow1 ow2
              hwrite1_info.2.2 hwrite2_info.2.2 hva_w with ⟨rfl, rfl⟩ | ⟨ow1', ow2'⟩
          · exact ⟨EventsPrefix.refl _, EventsPrefix.refl _, by simp [eventDelta],
              LowEq.mono (fun _ h => .inl h) hlow_l⟩
          · refine (pwp_bind_lqp (LQPLeaf.ArmFull.Functions.BigEndian acc.acctype) fun _ =>
              pwp_bind_physMemWrite ad1 _ acc _ _ hG0 hrelAcc _ _ (by
                (try dsimp only); rw [isFault2_none]; simp only [Bool.false_eq_true, ↓reduceIte]
                (try rw [sailM_pure_bind]); (try dsimp +zeta only); exact pwp_pure _ _)).ok
              D s1l s2l s1n s2n () () hlow_l ow1' ow2'
        refine ⟨(EventsPrefix.of_eq he1_d).trans (hp1w.trans hp1_post),
          (EventsPrefix.of_eq he2_d).trans
              (hp2w.trans
               ((EventsPrefix.of_eq he2j).trans
                (hp2_rd.trans ((EventsPrefix.of_eq he2l).trans hwrite2_info.1)))),
          ?_, ?_⟩
        · rw [hd1_full, hd2_full, List.map_append, List.map_append, List.map_append,
              List.map_append,
              hevw, hev_rd, hpwp_wr.2.2.1]
        · refine LowEq.mono (fun pa h => ?_) hpwp_wr.2.2.2
          rw [hd1_full, contentWrittenBytes_append, contentWrittenBytes_append]
          rcases h with hD | hW
          · exact .inl hD
          · exact .inr (List.mem_append_right _ hW)

/-! ## 8. Multi-single composition (`MemStepPair`) for `Mem_read__2` and `Mem_set__2` -/

end

private structure MemStepPair {α : Type} (m1 m2 : SailM α) : Prop where
  single1 : ∀ (s1 t1 : State) (v1 : α),
    DataMemRelease s1 → m1 s1 = .ok v1 t1 → MemSingleReach s1 t1 ∧ EventsPrefix s1 t1
  ok : ∀ (D : Nat → Prop) (s1 s2 t1 t2 : State) (v1 v2 : α),
    DataMemRelease s1 →
    LowEq D s1 s2 →
    m1 s1 = .ok v1 t1 →
    m2 s2 = .ok v2 t2 →
    (∀ pa ∈ nonDataReadBytesV2 (eventDelta s1 t1), ¬ D pa) →
    MemSingleReach s1 t1 ∧
    EventsPrefix s1 t1 ∧ EventsPrefix s2 t2 ∧
      (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2

private theorem msp_pure {α : Type} (a1 a2 : α) :
    MemStepPair (Pure.pure a1 : SailM α) (Pure.pure a2 : SailM α) :=
  ⟨fun _ _ _ _ h1 => by obtain ⟨rfl, rfl⟩ := pure_ok_elim h1; exact ⟨.refl _, EventsPrefix.refl _⟩,
   fun _ _ _ _ _ _ _ _ hlow h1 h2 _ => by
    obtain ⟨rfl, rfl⟩ := pure_ok_elim h1
    obtain ⟨rfl, rfl⟩ := pure_ok_elim h2
    exact ⟨.refl _, EventsPrefix.refl _, EventsPrefix.refl _, by simp [eventDelta],
      LowEq.mono (fun _ h => .inl h) hlow⟩⟩

private theorem msp_noOk {α : Type} {m1 m2 : SailM α} (hno : ∀ s a t, m1 s ≠ .ok a t) :
    MemStepPair m1 m2 :=
  ⟨fun _ _ _ _ h1 => (hno _ _ _ h1).elim,
   fun _ _ _ _ _ _ _ _ _ h1 _ _ => (hno _ _ _ h1).elim⟩

private theorem msp_bind_lqp {α β : Type} {x : SailM α} {k1 k2 : α → SailM β}
    (hx : LowEqPureAction x) (hk : ∀ a, MemStepPair (k1 a) (k2 a)) :
    MemStepPair (x >>= k1) (x >>= k2) :=
  ⟨fun s1 t1 b1 hrel h1 => by
    obtain ⟨a1, u1, ox1, ok1⟩ := bind_ok_elim h1
    obtain ⟨_, he1, _, hr1, _, hm1, _, _⟩ :=
      hx.ok (fun _ => False) s1 s1 u1 u1 a1 a1 ⟨UserContentRegsEq.refl _, fun _ _ => rfl,
                                                rfl⟩ ox1 ox1
    have hreach1 : MemSingleReach s1 u1 := .step (.pure_rm hr1 hm1 (by assumption)) (.refl _)
    obtain ⟨hreach2, hp1b⟩ := (hk a1).single1 u1 t1 b1 (hrel.afterReach hreach1) ok1
    exact ⟨hreach1.trans hreach2, (EventsPrefix.of_eq he1).trans hp1b⟩,
   fun D s1 s2 t1 t2 b1 b2 hrel hlow h1 h2 hpub => by
    obtain ⟨a1, u1, ox1, ok1⟩ := bind_ok_elim h1
    obtain ⟨a2, u2, ox2, ok2⟩ := bind_ok_elim h2
    obtain ⟨rfl, he1, he2, hr1, _, hm1, _, hlowa⟩ := hx.ok D s1 s2 u1 u2 a1 a2 hlow ox1 ox2
    have hreach1 : MemSingleReach s1 u1 := .step (.pure_rm hr1 hm1 (by assumption)) (.refl _)
    have hpub' : ∀ pa ∈ nonDataReadBytesV2 (eventDelta u1 t1), ¬ D pa := by
      intro pa hpa; apply hpub pa; simp [eventDelta, he1] at hpa ⊢; exact hpa
    obtain ⟨hreach2, hp1b, hp2b, hevb, hlowb⟩ :=
      (hk a1).ok D u1 u2 t1 t2 b1 b2 (hrel.afterReach hreach1) hlowa ok1 ok2 hpub'
    have hd1 : eventDelta s1 t1 = eventDelta u1 t1 := by simp [eventDelta, he1]
    have hd2 : eventDelta s2 t2 = eventDelta u2 t2 := by simp [eventDelta, he2]
    refine ⟨hreach1.trans hreach2, (EventsPrefix.of_eq he1).trans hp1b,
      (EventsPrefix.of_eq he2).trans hp2b, ?_, ?_⟩
    · rw [hd1, hd2, hevb]
    · rw [hd1]; exact hlowb⟩

private theorem msp_bind_any {α β : Type} {x1 x2 : SailM α} {k1 k2 : α → SailM β}
    (hx : MemStepPair x1 x2) (hk : ∀ a1 a2, MemStepPair (k1 a1) (k2 a2)) :
    MemStepPair (x1 >>= k1) (x2 >>= k2) :=
  ⟨fun s1 t1 b1 hrel h1 => by
    obtain ⟨a1, u1, ox1, ok1⟩ := bind_ok_elim h1
    obtain ⟨hreach1, hp1a⟩ := hx.single1 s1 u1 a1 hrel ox1
    obtain ⟨hreach2, hp1b⟩ := (hk a1 a1).single1 u1 t1 b1 (hrel.afterReach hreach1) ok1
    exact ⟨hreach1.trans hreach2, hp1a.trans hp1b⟩,
   fun D s1 s2 t1 t2 b1 b2 hrel hlow h1 h2 hpub => by
    obtain ⟨a1, u1, ox1, ok1⟩ := bind_ok_elim h1
    obtain ⟨a2, u2, ox2, ok2⟩ := bind_ok_elim h2
    obtain ⟨hreach1, hp1a⟩ := hx.single1 s1 u1 a1 hrel ox1
    obtain ⟨hreach2, hp1b⟩ := (hk a1 a2).single1 u1 t1 b1 (hrel.afterReach hreach1) ok1
    have hpub1 : ∀ pa ∈ nonDataReadBytesV2 (eventDelta s1 u1), ¬ D pa := by
      intro pa hpa; apply hpub pa
      rw [eventDelta_concat hp1a hp1b, nonDataReadBytesV2_append]
      exact List.mem_append_left _ hpa
    obtain ⟨_, _, hp2a, heva, hlowa⟩ := hx.ok D s1 s2 u1 u2 a1 a2 hrel hlow ox1 ox2 hpub1
    have hpub2 : ∀ pa ∈ nonDataReadBytesV2 (eventDelta u1 t1),
        ¬ (D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 u1)) := by
      intro pa hpa hD
      rcases hD with hD | hW
      · exact hpub pa (by rw [eventDelta_concat hp1a hp1b,
                              nonDataReadBytesV2_append]; exact List.mem_append_right _ hpa) hD
      · exact hrel.noDataInLaterWalk s1 u1 t1 (.refl _) hreach1 hreach2 pa hW hpa
    obtain ⟨_, _, hp2b, hevb, hlowb⟩ :=
      (hk a1 a2).ok (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 u1))
        u1 u2 t1 t2 b1 b2 (hrel.afterReach hreach1) hlowa ok1 ok2 hpub2
    refine ⟨hreach1.trans hreach2, hp1a.trans hp1b, hp2a.trans hp2b, ?_, ?_⟩
    · rw [eventDelta_concat hp1a hp1b, eventDelta_concat hp2a hp2b,
          List.map_append, List.map_append, heva, hevb]
    · refine LowEq.mono (fun pa h => ?_) hlowb
      rw [eventDelta_concat hp1a hp1b, contentWrittenBytes_append]
      rcases h with (hD | hW1) | hW2
      · exact .inl hD
      · exact .inr (List.mem_append_left _ hW1)
      · exact .inr (List.mem_append_right _ hW2)⟩

private theorem msp_map {α β : Type} (f : α → β) {m1 m2 : SailM α} (hm : MemStepPair m1 m2) :
    MemStepPair (f <$> m1) (f <$> m2) :=
  ⟨fun s1 t1 b1 hrel h1 => by
    simp only [Functor.map, EStateM.map] at h1
    cases o1 : m1 s1 with
    | error _ _ => rw [o1] at h1; cases h1
    | ok a1 u1 => rw [o1] at h1; cases h1; exact hm.single1 s1 t1 a1 hrel o1,
   fun D s1 s2 t1 t2 b1 b2 hrel hlow h1 h2 hpub => by
    simp only [Functor.map, EStateM.map] at h1 h2
    cases o1 : m1 s1 with
    | error _ _ => rw [o1] at h1; cases h1
    | ok a1 u1 =>
      cases o2 : m2 s2 with
      | error _ _ => rw [o2] at h2; cases h2
      | ok a2 u2 =>
        rw [o1] at h1; rw [o2] at h2; cases h1; cases h2
        exact hm.ok D s1 s2 t1 t2 a1 a2 hrel hlow o1 o2 hpub⟩

private theorem msp_ite {α : Type} (c : Prop) [Decidable c] {t1 t2 e1 e2 : SailM α}
    (ht : c → MemStepPair t1 t2) (he : ¬ c → MemStepPair e1 e2) :
    MemStepPair (if c then t1 else e1) (if c then t2 else e2) := by
  split
  · next hc => exact ht hc
  · next hc => exact he hc

private theorem msp_forIn_yield {β : Type} (range : IntRange) (init1 init2 : β)
    (body1 body2 : Int → β → SailM (ForInStep β))
    (hstep : ∀ i v1 v2, MemStepPair (body1 i v1) (body2 i v2))
    (hy1 : ∀ i v1 s1 r1 t1, body1 i v1 s1 = .ok r1 t1 → ∃ y1, r1 = .yield y1)
    (hy2 : ∀ i v2 s2 r2 t2, body2 i v2 s2 = .ok r2 t2 → ∃ y2, r2 = .yield y2) :
    MemStepPair (forIn range init1 body1) (forIn range init2 body2) := by
  have hloop : ∀ (v1 : β) (idx : Int) (al : (idx - range.start) % range.step = 0) (v2 : β),
      MemStepPair
        (IntRange.forIn'.loop range (fun i _ v => body1 i v) v1 idx al)
        (IntRange.forIn'.loop range (fun i _ v => body2 i v) v2 idx al) := by
    intro v1 idx al
    induction v1, idx, al using IntRange.forIn'.loop.induct range with
    | case1 v1 idx al mem ih =>
      intro v2
      rw [IntRange.forIn'.loop.eq_1, dite_eq_left mem]
      refine ⟨fun s1 t1 r1 hrel h1 => ?_, fun D s1 s2 t1 t2 r1 r2 hrel hlow h1 h2 hpub => ?_⟩
      · obtain ⟨w1, u1, ob1, ol1⟩ := bind_ok_elim h1
        obtain ⟨y1, rfl⟩ := hy1 idx v1 s1 w1 u1 ob1
        dsimp only at ol1
        obtain ⟨hreach1, hp1a⟩ := (hstep idx v1 v2).single1 s1 u1 (.yield y1) hrel ob1
        obtain ⟨hreach2, hp1b⟩ := (ih y1 v2).single1 u1 t1 r1 (hrel.afterReach hreach1) ol1
        exact ⟨hreach1.trans hreach2, hp1a.trans hp1b⟩
      · rw [IntRange.forIn'.loop.eq_1, dite_eq_left mem] at h2
        obtain ⟨w1, u1, ob1, ol1⟩ := bind_ok_elim h1
        obtain ⟨w2, u2, ob2, ol2⟩ := bind_ok_elim h2
        obtain ⟨y1, rfl⟩ := hy1 idx v1 s1 w1 u1 ob1
        obtain ⟨y2, rfl⟩ := hy2 idx v2 s2 w2 u2 ob2
        dsimp only at ol1 ol2
        obtain ⟨hreach1, hp1a⟩ := (hstep idx v1 v2).single1 s1 u1 (.yield y1) hrel ob1
        obtain ⟨hreach2, hp1b⟩ := (ih y1 y2).single1 u1 t1 r1 (hrel.afterReach hreach1) ol1
        have hpub1 : ∀ pa ∈ nonDataReadBytesV2 (eventDelta s1 u1), ¬ D pa := by
          intro pa hpa; apply hpub pa
          rw [eventDelta_concat hp1a hp1b, nonDataReadBytesV2_append]
          exact List.mem_append_left _ hpa
        obtain ⟨_, _, hp2a, heva, hlowa⟩ :=
          (hstep idx v1 v2).ok D s1 s2 u1 u2 (.yield y1) (.yield y2) hrel hlow ob1 ob2 hpub1
        have hpub2 : ∀ pa ∈ nonDataReadBytesV2 (eventDelta u1 t1),
            ¬ (D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 u1)) := by
          intro pa hpa hD
          rcases hD with hD | hW
          · exact hpub pa (by rw [eventDelta_concat hp1a hp1b,
                                  nonDataReadBytesV2_append]; exact List.mem_append_right _ hpa) hD
          · exact hrel.noDataInLaterWalk s1 u1 t1 (.refl _) hreach1 hreach2 pa hW hpa
        obtain ⟨_, _, hp2b, hevb, hlowb⟩ :=
          (ih y1 y2).ok (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 u1))
            u1 u2 t1 t2 r1 r2 (hrel.afterReach hreach1) hlowa ol1 ol2 hpub2
        refine ⟨hreach1.trans hreach2, hp1a.trans hp1b, hp2a.trans hp2b, ?_, ?_⟩
        · rw [eventDelta_concat hp1a hp1b, eventDelta_concat hp2a hp2b,
              List.map_append, List.map_append, heva, hevb]
        · refine LowEq.mono (fun pa h => ?_) hlowb
          rw [eventDelta_concat hp1a hp1b, contentWrittenBytes_append]
          rcases h with (hD | hW1) | hW2
          · exact .inl hD
          · exact .inr (List.mem_append_left _ hW1)
          · exact .inr (List.mem_append_right _ hW2)
    | case2 v1 idx al out =>
      intro v2
      rw [IntRange.forIn'.loop.eq_1, dite_eq_right out]
      refine ⟨fun s1 t1 r1 _ h1 => by obtain ⟨rfl, rfl⟩ :=
        pure_ok_elim h1; exact ⟨.refl _, EventsPrefix.refl _⟩,
       fun D s1 s2 t1 t2 r1 r2 _ hlow h1 h2 _ => ?_⟩
      rw [IntRange.forIn'.loop.eq_1, dite_eq_right out] at h2
      obtain ⟨rfl, rfl⟩ := pure_ok_elim h1
      obtain ⟨rfl, rfl⟩ := pure_ok_elim h2
      exact ⟨.refl _, EventsPrefix.refl _, EventsPrefix.refl _, by simp [eventDelta],
        LowEq.mono (fun _ h => .inl h) hlow⟩
  exact hloop init1 range.start (by simp) init2

private theorem msp_memSingle_read (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor)
    (al ip : Bool) (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc) :
    MemStepPair (AArch64_MemSingle_read__1 va sz acc al ip)
        (AArch64_MemSingle_read__1 va sz acc al ip) :=
  ⟨fun s1 t1 v1 hrel h1 =>
    ⟨.step (.read va sz acc al ip s1 t1 v1 hel (by assumption) h1) (.refl _),
     (memSingle_read_pair va sz acc al ip (fun _ => False) s1 s1 t1 t1 v1 v1 hel hrelAcc hrel
       ⟨UserContentRegsEq.refl _, fun _ _ => rfl, rfl⟩ h1 h1 (fun _ _ => id)).1⟩,
   fun D s1 s2 t1 t2 v1 v2 hrel hlow h1 h2 hpub =>
    let ⟨hp1, hp2, hev, hlow'⟩ := memSingle_read_pair va sz acc al ip D s1 s2 t1 t2 v1 v2 hel
        hrelAcc hrel hlow h1 h2 hpub
    ⟨.step (.read va sz acc al ip s1 t1 v1 hel (by assumption) h1) (.refl _), hp1, hp2, hev, hlow'⟩⟩

private theorem msp_memSingle_read0 (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor)
    (al : Bool) (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc) :
    MemStepPair (AArch64_MemSingle_read va sz acc al) (AArch64_MemSingle_read va sz acc al) := by
  unfold AArch64_MemSingle_read
  exact msp_map _ (msp_memSingle_read va sz acc al false hel hrelAcc)

private theorem msp_memSingle_set (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor)
    (al ip : Bool) (v1 v2 : BitVec (sz * 8)) (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc) :
    MemStepPair (AArch64_MemSingle_set__1 va sz acc al ip v1)
        (AArch64_MemSingle_set__1 va sz acc al ip v2) :=
  ⟨fun s1 t1 _ hrel h1 =>
    ⟨.step (.write va sz acc al ip v1 s1 t1 hel (by assumption) h1) (.refl _),
     (memSingle_set_pair va sz acc al ip v1 v1 hel hrelAcc (fun _ => False) s1 s1 t1 t1 hrel
       ⟨UserContentRegsEq.refl _, fun _ _ => rfl, rfl⟩ h1 h1 (fun _ _ => id)).1⟩,
   fun D s1 s2 t1 t2 _ _ hrel hlow h1 h2 hpub =>
    let ⟨hp1, hp2, hev, hlow'⟩ := memSingle_set_pair va sz acc al ip v1 v2 hel hrelAcc D s1 s2 t1 t2
        hrel hlow h1 h2 hpub
    ⟨.step (.write va sz acc al ip v1 s1 t1 hel (by assumption) h1) (.refl _), hp1, hp2, hev,
     hlow'⟩⟩

private theorem msp_memSingle_set0 (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor)
    (al : Bool) (v1 v2 : BitVec (sz * 8)) (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc) :
    MemStepPair (AArch64_MemSingle_set va sz acc al v1) (AArch64_MemSingle_set va sz acc al v2) :=
      by
  unfold AArch64_MemSingle_set
  exact msp_memSingle_set va sz acc al false _ _ hel hrelAcc

@[expose] public section

/-- The 8 release `Mem.Call` constructors (with `isReleaseAccType` for `AccessDescriptor`-bearing
    calls)
covering all 85 `.explicitDataMem` forms. -/
def isReleaseMemCall {α : Type} : Mem.Call α → Prop
  | .read _ _ acc => isReleaseAccType acc
  | .readP _ _ acc _ => isReleaseAccType acc
  | .write _ _ acc _ => isReleaseAccType acc
  | .writeP _ _ acc _ _ => isReleaseAccType acc
  | .writePO _ _ acc _ _ _ => isReleaseAccType acc
  | .atomic _ _ _ acc => isReleaseAccType acc
  | .setExclusive _ _ => True
  | .exclusivePass _ _ => True
  | _ => False


/-- Paired soundness for `Mem_read__2` (covers `Mem_read` and `Mem_read__1`) under `DataMemRelease`.
    -/
theorem memRead2_pair
    (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) (ispair hi : Bool)
    (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc)
    (D : Nat → Prop) (s1 s2 t1 t2 : State) (v1 v2 : BitVec (size * 8))
    (hrel : DataMemRelease s1) (hlow : LowEq D s1 s2)
    (h1 : Mem_read__2 va size acc ispair hi s1 = .ok v1 t1)
    (h2 : Mem_read__2 va size acc ispair hi s2 = .ok v2 t2)
    (hpub : ∀ pa ∈ nonDataReadBytesV2 (eventDelta s1 t1), ¬ D pa) :
    EventsPrefix s1 t1 ∧ EventsPrefix s2 t2 ∧
      (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2 := by
  have hmsp : MemStepPair (Mem_read__2 va size acc ispair hi) (Mem_read__2 va size acc ispair hi) :=
    by
    unfold Mem_read__2
    refine msp_bind_lqp (lqp_bind (lqp_occLabel 1640) fun l => lqp_undefined_Constraint l) fun _ =>
      msp_bind_lqp (lqp_bind (lqp_occLabel 1641) fun l => lqp_map _ (lqp_choose_bv l _)) fun val0 =>
      msp_bind_lqp (lqp_ite _
                    (fun _ => LQPLeaf.ArmFull.Functions.AArch64_UnalignedAccessFaults _ _ _)
                      (fun _ => lqp_pure false)) fun unf => ?_
    cases unf with
    | true =>
      dsimp only
      exact msp_noOk fun s a t h => by
        obtain ⟨_, _, h1, _⟩ := bind_ok_elim h
        obtain ⟨_, _, _, hab⟩ := bind_ok_elim h1
        exact abort_noOk _ _ _ _ _ hab
    | false =>
      dsimp only
      refine msp_bind_any ?_
          (fun _ _ => msp_bind_lqp (LQPLeaf.ArmFull.Functions.BigEndian acc.acctype) fun _ =>
           msp_pure _ _)
      refine msp_ite _ (fun _ =>
      msp_bind_any (msp_map _ (msp_memSingle_read _ _ _ _ _ hel hrelAcc)) fun _ _ =>
      msp_bind_any (msp_map _ (msp_memSingle_read _ _ _ _ _ hel hrelAcc)) fun _ _ => msp_pure _ _)
      fun _ =>
      msp_bind_lqp (lqp_bind (LQPLeaf.ArmFull.Functions.HaveLSE2Ext ()) fun b => lqp_ite _
                    (fun _ => LQPLeaf.ArmFull.Functions.AllInAlignedQuantity _ _ _)
                      (fun _ => lqp_pure false)) fun lse =>
      msp_ite _ (fun _ => msp_map _ (msp_memSingle_read _ _ _ _ _ hel hrelAcc)) fun _ =>
      msp_ite _ (fun _ =>
        msp_bind_lqp (lqp_assert _ _) fun _ =>
        msp_bind_lqp (lqp_bind (lqp_occLabel 1644) fun l => lqp_map _ (lqp_choose_bv l _)) fun _ =>
        msp_bind_lqp (lqp_bind (lqp_occLabel 1645) fun l => lqp_map _ (lqp_choose_bv l _)) fun _ =>
        msp_bind_lqp (lqp_bind (LQPLeaf.ArmFull.Functions.HaveLRCPC3Ext ()) fun b => lqp_pure
                      (b && hi)) fun lr =>
        msp_bind_any (msp_ite _
          (fun _ => msp_bind_any (msp_map _ (msp_memSingle_read0 _ _ _ _ hel hrelAcc)) fun _ _ =>
            msp_bind_any (msp_map _ (msp_memSingle_read0 _ _ _ _ hel hrelAcc)) fun _ _ => msp_pure _
              _)
          (fun _ => msp_bind_any (msp_map _ (msp_memSingle_read0 _ _ _ _ hel hrelAcc)) fun _ _ =>
            msp_bind_any (msp_map _ (msp_memSingle_read0 _ _ _ _ hel hrelAcc)) fun _ _ => msp_pure _
              _))
          fun _ _ => msp_pure _ _) fun _ =>
      msp_ite _ (fun _ => msp_map _ (msp_memSingle_read _ _ _ _ _ hel hrelAcc)) fun _ =>
      msp_bind_lqp (lqp_assert _ _) fun _ =>
      msp_bind_lqp (lqp_assert _ _) fun _ =>
      msp_bind_lqp (lqp_bind (lqp_occLabel 1642) fun l => lqp_map _ (lqp_choose_bv l _)) fun hh0 =>
      msp_bind_lqp (lqp_bind (lqp_occLabel 1643) fun l => lqp_map _ (lqp_choose_bv l _)) fun lh0 =>
      msp_bind_lqp (lqp_bind (LQPLeaf.ArmFull.Functions.HaveLRCPC3Ext ()) fun b => lqp_bind
                    (lqp_pure (b && ispair)) fun b2 => lqp_pure (b2 && hi)) fun lr =>
      msp_ite _
        (fun _ =>
          msp_bind_any (msp_bind_any (msp_forIn_yield _ hh0 hh0 _ _
            (fun _ _ _ => msp_bind_any (msp_memSingle_read0 _ _ _ _ hel hrelAcc) fun _ _ =>
             msp_bind_lqp (lqp_pure _) fun _ => msp_pure _ _)
            (fun _ _ _ _ _ h => by obtain ⟨_, _, _, h⟩ := bind_ok_elim h; obtain ⟨_, _, _, h⟩ :=
             bind_ok_elim h; obtain ⟨rfl, _⟩ := pure_ok_elim h; exact ⟨_, rfl⟩)
            (fun _ _ _ _ _ h => by obtain ⟨_, _, _, h⟩ := bind_ok_elim h; obtain ⟨_, _, _, h⟩ :=
             bind_ok_elim h; obtain ⟨rfl, _⟩ :=
               pure_ok_elim h; exact ⟨_, rfl⟩)) fun _ _ => msp_pure _ _) fun _ _ =>
          msp_bind_any (msp_bind_any (msp_forIn_yield _ lh0 lh0 _ _
            (fun _ _ _ => msp_bind_any (msp_memSingle_read0 _ _ _ _ hel hrelAcc) fun _ _ =>
             msp_bind_lqp (lqp_pure _) fun _ => msp_pure _ _)
            (fun _ _ _ _ _ h => by obtain ⟨_, _, _, h⟩ := bind_ok_elim h; obtain ⟨_, _, _, h⟩ :=
             bind_ok_elim h; obtain ⟨rfl, _⟩ := pure_ok_elim h; exact ⟨_, rfl⟩)
            (fun _ _ _ _ _ h => by obtain ⟨_, _, _, h⟩ := bind_ok_elim h; obtain ⟨_, _, _, h⟩ :=
             bind_ok_elim h; obtain ⟨rfl, _⟩ :=
               pure_ok_elim h; exact ⟨_, rfl⟩)) fun _ _ => msp_pure _ _) fun _ _ =>
          msp_pure _ _)
        (fun _ =>
          msp_bind_any (msp_memSingle_read0 _ _ _ _ hel hrelAcc) fun _ _ =>
          msp_bind_lqp lqp_constrainUnpredictable_devpage2 fun c =>
          msp_bind_lqp (lqp_assert _ _) fun _ =>
          msp_bind_any (msp_forIn_yield _ _ _ _ _
            (fun _ _ _ => msp_bind_any (msp_memSingle_read0 _ _ _ _ hel hrelAcc) fun _ _ =>
             msp_bind_lqp (lqp_pure _) fun _ => msp_pure _ _)
            (fun _ _ _ _ _ h => by obtain ⟨_, _, _, h⟩ := bind_ok_elim h; obtain ⟨_, _, _, h⟩ :=
             bind_ok_elim h; obtain ⟨rfl, _⟩ := pure_ok_elim h; exact ⟨_, rfl⟩)
            (fun _ _ _ _ _ h => by obtain ⟨_, _, _, h⟩ := bind_ok_elim h; obtain ⟨_, _, _, h⟩ :=
             bind_ok_elim h; obtain ⟨rfl, _⟩ :=
               pure_ok_elim h; exact ⟨_, rfl⟩)) fun _ _ => msp_pure _ _)
  let ⟨_, hp1, hp2, hev, hlow'⟩ := hmsp.ok D s1 s2 t1 t2 v1 v2 hrel hlow h1 h2 hpub
  exact ⟨hp1, hp2, hev, hlow'⟩

/-- Paired soundness for `Mem_set__2` (covers `Mem_set`, `Mem_set__1`, `Mem_set__2`) under
    `DataMemRelease`. -/
theorem memSet2_pair
    (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) (ispair hi : Bool)
    (v1 v2 : BitVec (size * 8))
    (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc)
    (D : Nat → Prop) (s1 s2 t1 t2 : State)
    (hrel : DataMemRelease s1) (hlow : LowEq D s1 s2)
    (h1 : Mem_set__2 va size acc ispair hi v1 s1 = .ok () t1)
    (h2 : Mem_set__2 va size acc ispair hi v2 s2 = .ok () t2)
    (hpub : ∀ pa ∈ nonDataReadBytesV2 (eventDelta s1 t1), ¬ D pa) :
    EventsPrefix s1 t1 ∧ EventsPrefix s2 t2 ∧
      (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2 := by
  have hmsp : MemStepPair (Mem_set__2 va size acc ispair hi v1)
      (Mem_set__2 va size acc ispair hi v2) :=
    by
    unfold Mem_set__2
    refine msp_bind_lqp (lqp_bind (lqp_occLabel 1646) fun l => lqp_undefined_Constraint l) fun _ =>
      msp_bind_lqp (lqp_bind (lqp_occLabel 1647) fun l => lqp_choose_bool l) fun jp =>
      msp_bind_lqp (lqp_ite _
                    (fun _ => LQPLeaf.ArmFull.Functions.AArch64_UnalignedAccessFaults _ _ _)
                      (fun _ => lqp_pure false)) fun unf => ?_
    cases unf with
    | true =>
      dsimp only
      exact msp_noOk fun s a t h => by
        obtain ⟨_, _, h1, _⟩ := bind_ok_elim h
        obtain ⟨_, _, _, hab⟩ := bind_ok_elim h1
        exact abort_noOk _ _ _ _ _ hab
    | false =>
      dsimp only
      refine msp_bind_lqp (LQPLeaf.ArmFull.Functions.BigEndian acc.acctype) fun be =>
      msp_bind_any (msp_ite _ (fun _ => msp_bind_lqp (lqp_assert _ _) fun _ => msp_pure _ _)
                    (fun _ => msp_pure _ _)) fun w1 w2 =>
      msp_ite _
        (fun _ =>
          msp_bind_lqp (lqp_assert _ _) fun _ =>
          msp_bind_lqp (lqp_bind (lqp_occLabel 1652) fun l => lqp_map _ (lqp_choose_bv l _)) fun _ =>
          msp_bind_lqp (lqp_bind (lqp_occLabel 1653) fun l => lqp_map _ (lqp_choose_bv l _)) fun _ =>
          msp_bind_any (msp_memSingle_set _ _ _ _ _ _ _ hel hrelAcc) fun _ _ =>
          msp_memSingle_set _ _ _ _ _ _ _ hel hrelAcc)
        fun _ =>
      msp_bind_lqp (lqp_bind (LQPLeaf.ArmFull.Functions.HaveLSE2Ext ()) fun b => lqp_ite _
                    (fun _ => LQPLeaf.ArmFull.Functions.AllInAlignedQuantity _ _ _)
                      (fun _ => lqp_pure false)) fun lse =>
      msp_ite _
        (fun _ => msp_bind_lqp (lqp_assert _ _) fun _ => msp_memSingle_set _ _ _ _ _ _ _ hel
         hrelAcc)
        fun _ =>
      msp_ite _
        (fun _ =>
          msp_bind_lqp (lqp_assert _ _) fun _ =>
          msp_bind_lqp (lqp_bind (lqp_occLabel 1650) fun l => lqp_map _ (lqp_choose_bv l _)) fun _ =>
          msp_bind_lqp (lqp_bind (lqp_occLabel 1651) fun l => lqp_map _ (lqp_choose_bv l _)) fun _ =>
          msp_bind_lqp (lqp_assert _ _) fun _ =>
          msp_bind_lqp (lqp_bind (LQPLeaf.ArmFull.Functions.HaveLRCPC3Ext ()) fun b => lqp_pure
                        (b && hi)) fun lr =>
          msp_ite _
            (fun _ =>
              msp_bind_lqp (lqp_assert _ _) fun _ =>
              msp_bind_any (msp_memSingle_set _ _ _ _ _ _ _ hel hrelAcc) fun _ _ =>
              msp_memSingle_set _ _ _ _ _ _ _ hel hrelAcc)
            (fun _ =>
              msp_bind_lqp (lqp_assert _ _) fun _ =>
              msp_bind_any (msp_memSingle_set _ _ _ _ _ _ _ hel hrelAcc) fun _ _ =>
              msp_memSingle_set _ _ _ _ _ _ _ hel hrelAcc))
        fun _ =>
      msp_ite _
        (fun _ => msp_bind_lqp (lqp_assert _ _) fun _ => msp_memSingle_set _ _ _ _ _ _ _ hel
         hrelAcc)
        fun _ =>
      msp_bind_lqp (lqp_assert _ _) fun _ =>
      msp_bind_lqp (lqp_bind (lqp_occLabel 1648) fun l => lqp_map _ (lqp_choose_bv l _)) fun _ =>
      msp_bind_lqp (lqp_bind (lqp_occLabel 1649) fun l => lqp_map _ (lqp_choose_bv l _)) fun _ =>
      msp_bind_lqp (lqp_bind (LQPLeaf.ArmFull.Functions.HaveLRCPC3Ext ()) fun b => lqp_bind
                    (lqp_pure (b && ispair)) fun b2 => lqp_pure (b2 && hi)) fun lr =>
      msp_ite _
        (fun _ =>
          msp_bind_lqp (lqp_assert _ _) fun _ =>
          msp_bind_any (msp_bind_any (msp_forIn_yield _ () () _ _
            (fun _ _ _ => msp_bind_any (msp_memSingle_set0 _ _ _ _ _ _ hel hrelAcc) fun _ _ =>
             msp_pure _ _)
            (fun _ _ _ _ _ h => by obtain ⟨_, _, _, h⟩ := bind_ok_elim h; obtain ⟨rfl, _⟩ :=
             pure_ok_elim h; exact ⟨_, rfl⟩)
            (fun _ _ _ _ _ h => by obtain ⟨_, _, _, h⟩ := bind_ok_elim h; obtain ⟨rfl, _⟩ :=
             pure_ok_elim h; exact ⟨_, rfl⟩)) fun _ _ => msp_pure () ()) fun _ _ =>
          msp_bind_any (msp_forIn_yield _ () () _ _
            (fun _ _ _ => msp_bind_any (msp_memSingle_set0 _ _ _ _ _ _ hel hrelAcc) fun _ _ =>
             msp_pure _ _)
            (fun _ _ _ _ _ h => by obtain ⟨_, _, _, h⟩ := bind_ok_elim h; obtain ⟨rfl, _⟩ :=
             pure_ok_elim h; exact ⟨_, rfl⟩)
            (fun _ _ _ _ _ h => by obtain ⟨_, _, _, h⟩ := bind_ok_elim h; obtain ⟨rfl, _⟩ :=
             pure_ok_elim h; exact ⟨_, rfl⟩)) fun _ _ => msp_pure () ())
        (fun _ =>
          msp_bind_any (msp_memSingle_set0 _ _ _ _ _ _ hel hrelAcc) fun _ _ =>
          msp_bind_lqp lqp_constrainUnpredictable_devpage2 fun c =>
          msp_bind_lqp (lqp_assert _ _) fun _ =>
          msp_bind_any (msp_forIn_yield _ () () _ _
            (fun _ _ _ => msp_bind_any (msp_memSingle_set0 _ _ _ _ _ _ hel hrelAcc) fun _ _ =>
             msp_pure _ _)
            (fun _ _ _ _ _ h => by obtain ⟨_, _, _, h⟩ := bind_ok_elim h; obtain ⟨rfl, _⟩ :=
             pure_ok_elim h; exact ⟨_, rfl⟩)
            (fun _ _ _ _ _ h => by obtain ⟨_, _, _, h⟩ := bind_ok_elim h; obtain ⟨rfl, _⟩ :=
             pure_ok_elim h; exact ⟨_, rfl⟩)) fun _ _ => msp_pure () ())
  let ⟨_, hp1, hp2, hev, hlow'⟩ := hmsp.ok D s1 s2 t1 t2 () () hrel hlow h1 h2 hpub
  exact ⟨hp1, hp2, hev, hlow'⟩

/-! ## 9. Release `Mem.Call` and `ProfOp` paired-soundness discharge -/


end


private theorem releaseMemCallPairSound_het
    {α β : Type} (c1 : Mem.Call α) (c2 : Mem.Call β) (D : Nat → Prop)
    (s1 s2 t1 t2 : State) (v1 : α) (v2 : β)
    (hrelCall : isReleaseMemCall c1)
    (hpubEq : callShape c1 = callShape c2)
    (hel0 : callEl0 c1)
    (hrel : DataMemRelease s1)
    (hlow : LowEq D s1 s2)
    (h1 : c1.run s1 = .ok v1 t1)
    (h2 : c2.run s2 = .ok v2 t2)
    (hpub : ∀ pa ∈ nonDataReadBytesV2 (eventDelta s1 t1), ¬ D pa)
    (hva : dataVATraceV2 (eventDelta s1 t1) = dataVATraceV2 (eventDelta s2 t2)) :
    EventsPrefix s1 t1 ∧ EventsPrefix s2 t2 ∧
      (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2 := by
  cases c1 with
  | read va1 sz1 acc1 =>
    cases c2 with
    | read va2 sz2 acc2 =>
      simp only [callShape, Prod.mk.injEq, Option.some.injEq, Int.ofNat_inj] at hpubEq
      obtain ⟨_, rfl, rfl, rfl, _⟩ := hpubEq
      change Mem_read va1 sz1 acc1 s1 = .ok v1 t1 at h1
      change Mem_read va1 sz1 acc1 s2 = .ok v2 t2 at h2
      unfold Mem_read at h1 h2
      obtain ⟨_, s1a, oa1, h1⟩ := bind_ok_elim h1
      obtain ⟨_, s2a, oa2, h2⟩ := bind_ok_elim h2
      obtain ⟨_, hs1a⟩ := assert_ok_elim _ _ oa1; obtain ⟨_, hs2a⟩ := assert_ok_elim _ _ oa2
      subst s1a; subst s2a
      simp only [Functor.map, EStateM.map] at h1 h2
      cases om1 : Mem_read__2 va1 sz1 acc1 false false s1 with
      | error _ _ => rw [om1] at h1; cases h1
      | ok w1 u1 =>
        cases om2 : Mem_read__2 va1 sz1 acc1 false false s2 with
        | error _ _ => rw [om2] at h2; cases h2
        | ok w2 u2 =>
          rw [om1] at h1; rw [om2] at h2; cases h1; cases h2
          exact memRead2_pair va1 sz1 acc1 false false hel0 hrelCall D s1 s2 t1 t2 w1 w2 hrel hlow
              om1 om2 hpub
    | _ => simp [callShape] at hpubEq
  | readP va1 sz1 acc1 p1 =>
    cases c2 with
    | readP va2 sz2 acc2 p2 =>
      simp only [callShape, Prod.mk.injEq, Option.some.injEq, Int.ofNat_inj] at hpubEq
      obtain ⟨_, rfl, rfl, rfl, rfl, _⟩ := hpubEq
      change Mem_read__1 va1 sz1 acc1 p1 s1 = .ok v1 t1 at h1
      change Mem_read__1 va1 sz1 acc1 p1 s2 = .ok v2 t2 at h2
      unfold Mem_read__1 at h1 h2
      obtain ⟨_, s1a, oa1, h1⟩ := bind_ok_elim h1
      obtain ⟨_, s2a, oa2, h2⟩ := bind_ok_elim h2
      obtain ⟨_, hs1a⟩ := assert_ok_elim _ _ oa1; obtain ⟨_, hs2a⟩ := assert_ok_elim _ _ oa2
      subst s1a; subst s2a
      simp only [Functor.map, EStateM.map] at h1 h2
      cases om1 : Mem_read__2 va1 sz1 acc1 p1 false s1 with
      | error _ _ => rw [om1] at h1; cases h1
      | ok w1 u1 =>
        cases om2 : Mem_read__2 va1 sz1 acc1 p1 false s2 with
        | error _ _ => rw [om2] at h2; cases h2
        | ok w2 u2 =>
          rw [om1] at h1; rw [om2] at h2; cases h1; cases h2
          exact memRead2_pair va1 sz1 acc1 p1 false hel0 hrelCall D s1 s2 t1 t2 w1 w2 hrel hlow om1
              om2 hpub
    | _ => simp [callShape] at hpubEq
  | write va1 sz1 acc1 w1 =>
    cases c2 with
    | write va2 sz2 acc2 w2 =>
      simp only [callShape, Prod.mk.injEq, Option.some.injEq, Int.ofNat_inj] at hpubEq
      obtain ⟨_, rfl, rfl, rfl, _⟩ := hpubEq
      exact memSet2_pair va1 sz1 acc1 false false (Sail.BitVec.castWidth w1)
          (Sail.BitVec.castWidth w2)
        hel0 hrelCall D s1 s2 t1 t2 hrel hlow h1 h2 hpub
    | _ => simp [callShape] at hpubEq
  | writeP va1 sz1 acc1 p1 w1 =>
    cases c2 with
    | writeP va2 sz2 acc2 p2 w2 =>
      simp only [callShape, Prod.mk.injEq, Option.some.injEq, Int.ofNat_inj] at hpubEq
      obtain ⟨_, rfl, rfl, rfl, rfl, _⟩ := hpubEq
      exact memSet2_pair va1 sz1 acc1 p1 false (Sail.BitVec.castWidth w1) (Sail.BitVec.castWidth w2)
        hel0 hrelCall D s1 s2 t1 t2 hrel hlow h1 h2 hpub
    | _ => simp [callShape] at hpubEq
  | writePO va1 sz1 acc1 p1 hi1 w1 =>
    cases c2 with
    | writePO va2 sz2 acc2 p2 hi2 w2 =>
      simp only [callShape, Prod.mk.injEq, Option.some.injEq, Int.ofNat_inj] at hpubEq
      obtain ⟨_, rfl, rfl, rfl, rfl, rfl, _⟩ := hpubEq
      exact memSet2_pair va1 sz1 acc1 p1 hi1 w1 w2 hel0 hrelCall D s1 s2 t1 t2 hrel hlow h1 h2 hpub
    | _ => simp [callShape] at hpubEq
  | atomic va1 cmp1 op1 acc1 =>
    cases c2 with
    | atomic va2 cmp2 op2 acc2 =>
      simp only [callShape, Prod.mk.injEq, Option.some.injEq, Int.ofNat_inj] at hpubEq
      obtain ⟨_, rfl, rfl, rfl, _⟩ := hpubEq
      exact memAtomic_pair va1 cmp1 op1 cmp2 op2 acc1 hel0 hrelCall D s1 s2 t1 t2 v1 v2 hrel hlow h1
          h2 hpub hva
    | _ => simp [callShape] at hpubEq
  | setExclusive va1 sz1 =>
    cases c2 with
    | setExclusive va2 sz2 =>
      simp only [callShape, Prod.mk.injEq, Option.some.injEq] at hpubEq
      obtain ⟨_, rfl, rfl, _⟩ := hpubEq
      exact setExclusive_pair va1 sz1 D s1 s2 t1 t2 hrel hlow h1 h2 hpub
    | _ => simp [callShape] at hpubEq
  | exclusivePass va1 sz1 =>
    cases c2 with
    | exclusivePass va2 sz2 =>
      simp only [callShape, Prod.mk.injEq, Option.some.injEq] at hpubEq
      obtain ⟨_, rfl, rfl, _⟩ := hpubEq
      exact (exclusivePass_pair va1 sz1 D s1 s2 t1 t2 v1 v2 hrel hlow h1 h2 hpub).2
    | _ => simp [callShape] at hpubEq
  | atomicRCW _ _ _ _ | tagRead _ _ | tagWrite _ _ _ | load64B _ _ | store64B _ _ _
  | store64BRet _ _ _ | gcsPush _ | gcsPop _ _ =>
    exact hrelCall.elim

@[expose] public section

/-- Discharges restated `MemCallPairSound` for all 8 release `Mem.Call` constructors under
    `DataMemRelease`. -/
theorem releaseMemCallPairSound
    {α : Type} (c1 c2 : Mem.Call α) (D : Nat → Prop) (s1 s2 t1 t2 : State) (v1 v2 : α)
    (hrelCall : isReleaseMemCall c1)
    (hpubEq : CallPublicEq c1 c2)
    (hel0 : callEl0 c1)
    (hrel : DataMemRelease s1)
    (hlow : LowEq D s1 s2)
    (h1 : c1.run s1 = .ok v1 t1)
    (h2 : c2.run s2 = .ok v2 t2)
    (hpub : ∀ pa ∈ nonDataReadBytesV2 (eventDelta s1 t1), ¬ D pa)
    (hva : dataVATraceV2 (eventDelta s1 t1) = dataVATraceV2 (eventDelta s2 t2)) :
    EventsPrefix s1 t1 ∧ EventsPrefix s2 t2 ∧
      (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2 :=
  releaseMemCallPairSound_het c1 c2 D s1 s2 t1 t2 v1 v2 hrelCall hpubEq hel0 hrel hlow h1 h2 hpub
      hva

/-- Paired soundness for `SPESampleExtendedLoadStore` (identical arguments): zero events, preserves
    `LowEq D`. -/
theorem speSampleExtendedLoadStore_pair (ar excl at' : BitVec 1) (isLoad : Bool)
    (D : Nat → Prop) (s1 s2 t1 t2 : State)
    (hlow : LowEq D s1 s2)
    (h1 : SPESampleExtendedLoadStore ar excl at' isLoad s1 = .ok () t1)
    (h2 : SPESampleExtendedLoadStore ar excl at' isLoad s2 = .ok () t2) :
    t1.events = s1.events ∧ t2.events = s2.events ∧ LowEq D t1 t2 := by
  have hwr_eq : ∀ (r1 r2 : Regs) (c : BitVec 2) (sc : BitVec 8) (v : Bool) (ot : OpType),
      UserContentRegsEq r1 r2 →
      UserContentRegsEq
        (Register.SPESampleOpType.set ot
         (Register.SPESampleSubclassValid.set v
          (Register.SPESampleSubclass.set sc (Register.SPESampleClass.set c r1))))
        (Register.SPESampleOpType.set ot
         (Register.SPESampleSubclassValid.set v
          (Register.SPESampleSubclass.set sc (Register.SPESampleClass.set c r2)))) :=
          by
    intro r1 r2 c sc v ot hr
    change _ = userContentOf _ _
    have h2 : r2 = userContentOf r1 r2 := hr
    calc Register.SPESampleOpType.set ot
        (Register.SPESampleSubclassValid.set v
         (Register.SPESampleSubclass.set sc (Register.SPESampleClass.set c r2)))
        = Register.SPESampleOpType.set ot (Register.SPESampleSubclassValid.set v
                                           (Register.SPESampleSubclass.set sc
                                            (Register.SPESampleClass.set c (userContentOf r1 r2))))
                                            := congrArg (fun r => Register.SPESampleOpType.set ot
                                                         (Register.SPESampleSubclassValid.set v
                                                          (Register.SPESampleSubclass.set sc
                                                           (Register.SPESampleClass.set c r)))) h2
      _ = userContentOf
          (Register.SPESampleOpType.set ot
           (Register.SPESampleSubclassValid.set v
            (Register.SPESampleSubclass.set sc (Register.SPESampleClass.set c r1))))
            (Register.SPESampleOpType.set ot
             (Register.SPESampleSubclassValid.set v
              (Register.SPESampleSubclass.set sc (Register.SPESampleClass.set c r2)))) :=
              rfl
  unfold SPESampleExtendedLoadStore at h1 h2
  simp only [ArmFull.writeReg, PreSail.writeReg, modify,
    Bind.bind, EStateM.bind] at h1 h2
  cases isLoad with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
    cases h1; cases h2
    refine ⟨rfl, rfl, hwr_eq _ _ _ _ _ _ hlow.regs, hlow.mem, ?_⟩
    have hr := hlow.rest; cases s1; cases s2; simp only at hr ⊢; cases hr; rfl
  | true =>
    simp only [↓reduceIte] at h1 h2
    cases hb : (at' == 1#1) <;> (rw [hb] at h1 h2; simp only [Bool.false_eq_true, ↓reduceIte] at h1
                                 h2; cases h1; cases h2)
    · refine ⟨rfl, rfl, hwr_eq _ _ _ _ _ _ hlow.regs, hlow.mem, ?_⟩
      have hr := hlow.rest; cases s1; cases s2; simp only at hr ⊢; cases hr; rfl
    · refine ⟨rfl, rfl, hwr_eq _ _ _ _ _ _ hlow.regs, hlow.mem, ?_⟩
      have hr := hlow.rest; cases s1; cases s2; simp only at hr ⊢; cases hr; rfl

/-- Paired soundness for `SPESetDataVirtualAddress` (identical VA): zero events, preserves `LowEq
    D`. -/
theorem speSetDataVA_pair (va : BitVec 64)
    (D : Nat → Prop) (s1 s2 t1 t2 : State)
    (hlow : LowEq D s1 s2)
    (h1 : SPESetDataVirtualAddress va s1 = .ok () t1)
    (h2 : SPESetDataVirtualAddress va s2 = .ok () t2) :
    t1.events = s1.events ∧ t2.events = s2.events ∧ LowEq D t1 t2 := by
  have hwr_eq : ∀ (r1 r2 : Regs) (a : Vector (BitVec 64) 32) (v : Vector Bool 32),
      UserContentRegsEq r1 r2 →
      UserContentRegsEq
        (Register.SPESampleAddressValid.set v (Register.SPESampleAddress.set a r1))
        (Register.SPESampleAddressValid.set v (Register.SPESampleAddress.set a r2)) := by
    intro r1 r2 a v hr
    change _ = userContentOf _ _
    have h2 : r2 = userContentOf r1 r2 := hr
    calc Register.SPESampleAddressValid.set v (Register.SPESampleAddress.set a r2)
        = Register.SPESampleAddressValid.set v (Register.SPESampleAddress.set a
                                                (userContentOf r1 r2)) := congrArg
                                                (fun r => Register.SPESampleAddressValid.set v
                                                 (Register.SPESampleAddress.set a r)) h2
      _ = userContentOf (Register.SPESampleAddressValid.set v (Register.SPESampleAddress.set a r1))
            (Register.SPESampleAddressValid.set v (Register.SPESampleAddress.set a r2)) := rfl
  have hwr_eq2 : ∀ (r1 r2 : Regs) (a1 a2 : Vector (BitVec 64) 32) (v : Vector Bool 32),
      UserContentRegsEq r1 r2 →
      UserContentRegsEq
        (Register.SPESampleAddressValid.set v
         (Register.SPESampleAddress.set a2 (Register.SPESampleAddress.set a1 r1)))
        (Register.SPESampleAddressValid.set v
         (Register.SPESampleAddress.set a2 (Register.SPESampleAddress.set a1 r2))) :=
          by
    intro r1 r2 a1 a2 v hr
    change _ = userContentOf _ _
    have h2 : r2 = userContentOf r1 r2 := hr
    calc Register.SPESampleAddressValid.set v
        (Register.SPESampleAddress.set a2 (Register.SPESampleAddress.set a1 r2))
        = Register.SPESampleAddressValid.set v (Register.SPESampleAddress.set a2
                                                (Register.SPESampleAddress.set a1
                                                 (userContentOf r1 r2))) := congrArg (fun r =>
                                                 Register.SPESampleAddressValid.set v
                                                     (Register.SPESampleAddress.set a2
                                                      (Register.SPESampleAddress.set a1 r))) h2
      _ = userContentOf
          (Register.SPESampleAddressValid.set v
           (Register.SPESampleAddress.set a2 (Register.SPESampleAddress.set a1 r1)))
            (Register.SPESampleAddressValid.set v
             (Register.SPESampleAddress.set a2 (Register.SPESampleAddress.set a1 r2))) :=
              rfl
  unfold SPESetDataVirtualAddress at h1 h2
  have hpst : (Register.PSTATE.get s2.regs).EL = (Register.PSTATE.get s1.regs).EL :=
    uc_pstate_el hlow.regs
  obtain ⟨ps1, u0a, op1, h1⟩ := bind_ok_elim h1
  obtain ⟨ps2, u0b, op2, h2⟩ := bind_ok_elim h2
  simp only [ArmFull.readReg, PreSail.readReg, get, getThe, MonadStateOf.get,
    Bind.bind, EStateM.bind, EStateM.get, Pure.pure, EStateM.pure] at op1 op2
  cases op1; cases op2
  obtain ⟨tbi1, u1, ot1, h1⟩ := bind_ok_elim h1
  obtain ⟨tbi2, u2, ot2, h2⟩ := bind_ok_elim h2
  rw [hpst] at ot2
  obtain ⟨rfl, he1a, he2a, _, _, _, _, hlow_a⟩ :=
    (LQPLeaf.ArmFull.Functions.EffectiveTBI va false (Register.PSTATE.get s1.regs).EL).ok D s1 s2 u1
        u2 tbi1 tbi2 hlow ot1 ot2
  obtain ⟨nt1, u1b, on1, h1⟩ := bind_ok_elim h1
  obtain ⟨nt2, u2b, on2, h2⟩ := bind_ok_elim h2
  obtain ⟨rfl, he1b, he2b, _, _, _, _, hlow_b⟩ :=
    lqp_impdef_spe_nontbi.ok D u1 u2 u1b u2b nt1 nt2 hlow_a on1 on2
  have haddr : Register.SPESampleAddress.get u2b.regs = Register.SPESampleAddress.get u1b.regs :=
    uc_speAddr hlow_b.regs
  have hval : Register.SPESampleAddressValid.get u2b.regs = Register.SPESampleAddressValid.get
      u1b.regs :=
    uc_speAddrValid hlow_b.regs
  cases hb : (tbi1 == 1#1 || !nt1) with
  | true =>
    rw [hb] at h1 h2
    simp only [↓reduceIte, ArmFull.readReg, PreSail.readReg, ArmFull.writeReg, PreSail.writeReg,
      get, getThe, MonadStateOf.get, modify,
      Bind.bind, EStateM.bind, EStateM.get, Pure.pure, EStateM.pure] at h1 h2
    cases h1; cases h2
    refine ⟨he1b.trans he1a, he2b.trans he2a, ?_, hlow_b.mem, ?_⟩
    · have hval' : ∀ a, Register.SPESampleAddressValid.get
        (Register.SPESampleAddress.set a u2b.regs) = Register.SPESampleAddressValid.get
            (Register.SPESampleAddress.set a u1b.regs) :=
      fun _ => hval
      simp only [haddr, hval']; exact hwr_eq _ _ _ _ hlow_b.regs
    · have hr := hlow_b.rest; cases u1b; cases u2b; simp only at hr ⊢; cases hr; rfl
  | false =>
    rw [hb] at h1 h2
    simp only [Bool.false_eq_true, ↓reduceIte, ArmFull.readReg, PreSail.readReg, ArmFull.writeReg,
               PreSail.writeReg,
      get, getThe, MonadStateOf.get, modify,
      Bind.bind, EStateM.bind, EStateM.get, Pure.pure, EStateM.pure] at h1 h2
    cases h1; cases h2
    refine ⟨he1b.trans he1a, he2b.trans he2a, ?_, hlow_b.mem, ?_⟩
    · have hval' : ∀ a1 a2, Register.SPESampleAddressValid.get
        (Register.SPESampleAddress.set a2 (Register.SPESampleAddress.set a1 u2b.regs)) =
            Register.SPESampleAddressValid.get
                (Register.SPESampleAddress.set a2 (Register.SPESampleAddress.set a1 u1b.regs)) :=
      fun _ _ => hval
      have haddr' : ∀ a1, Register.SPESampleAddress.get (Register.SPESampleAddress.set a1 u2b.regs)
          = Register.SPESampleAddress.get (Register.SPESampleAddress.set a1 u1b.regs) :=
        fun _ => rfl
      simp only [haddr, haddr', hval']; exact hwr_eq2 _ _ _ _ _ hlow_b.regs
    · have hr := hlow_b.rest; cases u1b; cases u2b; simp only at hr ⊢; cases hr; rfl

/-- Paired soundness for `PMUEvent` when SPE is not in flight and PMU is disabled (`PMCR_EL0.E = 0`,
    `MDCR_EL2.HPME = 0`). -/
theorem pmuEvent_pair (ev : BitVec 16)
    (D : Nat → Prop) (s1 s2 t1 t2 : State)
    (hspe : Register.SPESampleInFlight.get s1.regs = false)
    (hpmcr : _get_PMCR_EL0_Type_E (Register.PMCR_EL0.get s1.regs) = 0#1)
    (hmdcr : _get_MDCR_EL2_Type_HPME (Register.MDCR_EL2.get s1.regs) = 0#1)
    (hlow : LowEq D s1 s2)
    (h1 : PMUEvent ev s1 = .ok () t1)
    (h2 : PMUEvent ev s2 = .ok () t2) :
    t1.events = s1.events ∧ t2.events = s2.events ∧ LowEq D t1 t2 := by
  have hspe2 : Register.SPESampleInFlight.get s2.regs = false :=
    (uc_speInFlight hlow.regs).trans hspe
  have hpmcr2 : _get_PMCR_EL0_Type_E (Register.PMCR_EL0.get s2.regs) = 0#1 := by
    rw [uc_pmcr hlow.regs]; exact hpmcr
  have hmdcr2 : _get_MDCR_EL2_Type_HPME (Register.MDCR_EL2.get s2.regs) = 0#1 := by
    rw [uc_mdcr hlow.regs]; exact hmdcr
  unfold PMUEvent PMUEvent__1 at h1 h2
  simp only [ArmFull.readReg, PreSail.readReg, get, getThe, MonadStateOf.get,
    Bind.bind, EStateM.bind, EStateM.get, Pure.pure, EStateM.pure,
    hspe, hspe2, hpmcr, hpmcr2, hmdcr, hmdcr2, beq_self_eq_true, Bool.false_eq_true,
        ↓reduceIte] at h1 h2
  cases h1; cases h2
  exact ⟨rfl, rfl, hlow⟩


end
end IsaWitness.Std.Leak.Rel2
