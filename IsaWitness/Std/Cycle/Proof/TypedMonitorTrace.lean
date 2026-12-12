module
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.DataMemory
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischargeRel2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.Translate
import all IsaWitness.Std.Kit.Translate.Internal.View
import all IsaWitness.Std.Arch.Translate.Defs.L2.Loop
public import IsaWitness.Std.Cycle.Proof.S3TypedMonitor
public import IsaWitness.Std.Cycle.Proof.S3TypedSingleBytes
import all IsaWitness.Std.Cycle.Proof.S3TypedSingleBytes
import all IsaWitness.Std.Cycle.Proof.S3TypedWalkTrace
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatMon
import all IsaWitness.Std.Arch.Translate.Defs.L2.S1Top
import all IsaWitness.Std.Arch.Translate.Defs.L2.Igp
import all IsaWitness.Std.Arch.Translate.Defs.Run
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatDefs
import all IsaWitness.Std.Arch.Memory.Defs.StoreStmt
import all IsaWitness.Std.Arch.Memory.Defs.StoreCross
import all IsaWitness.Std.Model.UserView.LocAlg
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveMonitorNoME
import all IsaWitness.Std.Arch.Memory.Internal.ExclusiveMonitor
import all IsaWitness.Std.Arch.Memory.Defs.ExclusiveMonitor
import all IsaWitness.Std.Kit.Memory.Internal.AccDescAtomicEL0
import all IsaWitness.Std.Kit.Memory.Internal.AccDesc
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSysCore
import all IsaWitness.Std.Cycle.Proof.S3GapExclusive
import all IsaWitness.Std.Cycle.Proof.S3ExclusiveCall
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.Std.Mem.Store IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor

open IsaWitness.Std.Leak.FlatMon
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false

public section
/-- A monitor walk is silent even when it returns a fault descriptor. -/
private theorem monitor_walk {W : Footprint} {sX s : State} {va : BitVec 64}
    {size : Nat} {acc : AccessDescriptor} {c : Cfg}
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (hs : InScope s va acc c) (gpr : acc.acctype = .AccessType_GPR)
    (aligned : Bool) (u m : State) (ad : AddressDescriptor) (hr : u.regs = s.regs) (hm : u.mem = s.mem)
    (hrun : AArch64_TranslateAddress va acc aligned size u = .ok ad m) :
    EventsPrefix u m ∧ dataVATraceV2 (eventDelta u m) = [] := by
  have ctrl := controls ram inv host
  have nf : (accessOf acc aligned).fetch = false := by
    simp only [accessOf, gpr]; rfl
  have hmem : memOf u = memOf s := by unfold memOf; rw [hm]
  have hu : InScope u va acc c := Mem.Store.inScope_transport hs hr (by rw [hmem])
    (fun x hx => by rw [hm]; exact hx)
  obtain ⟨ad', m', he, alt, halt, evs, hag, hclass, hframe, hlog, _⟩ :=
    translateAddress_with_classV2 hu.toV2 hu.toV2.kind aligned size
  rw [hrun] at he
  cases he
  have hts := Rel2.tscope_of_regs_eq ctrl hr
  obtain ⟨hp, hng⟩ := translateAddress_nonGicNonExplicit va acc aligned size hs.el0 u m ad
    hts.1.1 hts.1.2 hts.2.1 hts.2.2.1 hts.2.2.2 hrun
  have hev : eventDelta u m = evs := by
    apply eventDelta_of_append
    have eq := hframe.2.2.1
    have hnf : (acc.acctype == AccessType.AccessType_IFETCH) = false := by rw [gpr]; rfl
    unfold leafBase at eq
    split at eq
    · simpa only [regsAt, hnf, Bool.false_eq_true, ↓reduceIte] using eq
    · exact eq
  rw [hmem] at halt hlog
  refine ⟨hp, (nonGicNonExplicit_to_dataVATraceV2_nil hng ?_).2.2⟩
  · rw [hev]
    rintro _ h pa n v k tag rfl
    have hd := read_in_walk halt hlog h
    have hb := takenInv_walkBacked ram (takenInv_of_execInvW inv) hs.cfg
      (inv.1.1.2.2.2.2.1 va) nf pa hd 0 (by decide)
    exact beq_eq_false_iff_ne.mp (Bool.or_eq_false_iff.mp hb.2).1

private theorem monitorAddress_trace {W : Footprint} {sX : State} {s : State} {va : BitVec 64} {n : Nat} {op : MemOp} {C : Cfg} {α : Type}
    {next : AddressDescriptor → SailM α} {v : α} {t : State}
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (scope : InScope s va (monitorAccess op s) C) (memory : MemPremises s)
    (security : SecurityEncodingValid s.regs) (bound : n ≤ 16)
    (h : addressCheck op va n next s = .ok v t) :
    ∃ ad u, EventsPrefix s u ∧ dataVATraceV2 (eventDelta s u) = [] ∧ next ad u = .ok v t := by
  let acc := monitorAccess op s
  have gpr : acc.acctype = .AccessType_GPR := rfl
  have noLs64 : acc.ls64 = false := rfl
  unfold addressCheck at h
  have mk := createAccDescExLDST_run op false false s scope.execEL0 scope.noA32 scope.aa64el0 security scope.aarch64
  rw [bind_okS mk] at h
  let prepared := skipState (accSites s.regs) (bumpState 769 s)
  have frame : Frame s prepared := (Store.frame_bump 769 s).trans (frame_skip _ _)
  obtain ⟨fb, cut, hg, -, effect⟩ := exclusiveAtomicAlignment_run (va := va) (n := n) scope.execEL0 scope.noA32
    scope.aa64el0 memory gpr rfl noLs64 rfl bound frame
  have atCut := frame.trans effect
  obtain ⟨fb', cut', hg', h⟩ := bind_ok h
  have e : (EStateM.Result.ok fb' cut' : EStateM.Result _ State Bool) = .ok fb cut := hg'.symm.trans hg
  injection e with e1 e2
  subst e1 e2
  cases fb'
  · simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨ad, u, ht, hk⟩ := bind_ok h
    change AArch64_TranslateAddress va (monitorAccess op s) (IsAligned__1 va n) (n : Int) cut' = .ok ad u at ht
    obtain ⟨p, e⟩ := monitor_walk (size := n) ram inv host scope gpr (IsAligned__1 va n)
      cut' u ad atCut.1 atCut.2.1 ht
    refine ⟨ad, u, (EventsPrefix.of_eq atCut.2.2.1).trans p, ?_, hk⟩
    unfold eventDelta at e
    rw [atCut.2.2.1] at e
    exact e
  · obtain ⟨f, u1, -, h1⟩ := bind_ok h
    obtain ⟨_, u2, h3, -⟩ := bind_ok h1
    exact (Leak.abort_noOk va f _ _ _ h3).elim

variable {W : Footprint} {sX s t : State} {va : BitVec 64} {n : Nat}

theorem setExclusive_trace (hw : WriteFpOK W) (disj : W.Pairwise Exception.Disj)
    (mon : Loc.bBool .__ExclusiveMonitorSet ∈ W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : MemPremises sX) (inv : ExecInvW W sX s)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (width : SizeOK n) (hr : AArch64_SetExclusiveMonitors va (n : Int) s = .ok () t) :
    ExecInvW W sX t ∧ EventsPrefix s t ∧ dataVATraceV2 (eventDelta s t) = [] := by
  have inv1 := execInvW_setExclusiveMonitor disj mon inv
  obtain ⟨el,ss,k,p,sec⟩ := monitorAccess_facts inv1 .MemOp_LOAD
  obtain ⟨c,scope⟩ := inScope_of_execInvW ram inv1 va _ el ss k p
  have memory := memPremises_of_execInvW ram inv1 mem
  have bound := (size_bounds width).2
  have h := setExclusive_runOK2 hw disj mon ha inv scope memory sec bound
  rw [hr] at h
  rw [setExclusiveMonitors_run, setMonitor] at hr
  have wrote : writeReg Register.__ExclusiveMonitorSet true s = .ok () (monitorSetState s) := rfl
  rw [bind_okS wrote] at hr
  obtain ⟨ad, u, pre, tags, hk⟩ := monitorAddress_trace ram inv1 host scope memory sec bound hr
  have htu : t = u := by cases hk; rfl
  subst htu
  exact ⟨h, pre, tags⟩

theorem exclusivePass_trace {b : Bool} (hw : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : MemPremises sX) (inv : ExecInvW W sX s)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (width : SizeOK n) (hr : AArch64_ExclusiveMonitorsPass va (n : Int) s = .ok b t) :
    ExecInvW W sX t ∧ EventsPrefix s t ∧ dataVATraceV2 (eventDelta s t) = [] := by
  obtain ⟨el,ss,k,p,sec⟩ := monitorAccess_facts inv .MemOp_STORE
  obtain ⟨c,scope⟩ := inScope_of_execInvW ram inv va _ el ss k p
  have memory := memPremises_of_execInvW ram inv mem
  have bound := (size_bounds width).2
  have h := exclusivePass_runOK2 hw ha inv scope memory sec bound
  rw [hr] at h
  rw [exclusiveMonitorsPass_run, passMonitor] at hr
  obtain ⟨ad, u, pre, tags, hk⟩ := monitorAddress_trace ram inv host scope memory sec bound hr
  have htu : t.events = u.events ∧ t.tags = u.tags := by
    cases hF : IsFault ad
    · simp only [hF, Bool.false_eq_true, ite_false] at hk
      have hk' : passAt ad u = .ok b t := hk
      rw [passAt_run] at hk'
      dsimp only at hk'
      split at hk' <;> (cases hk'; exact ⟨rfl, rfl⟩)
    · simp only [hF, ite_true] at hk
      obtain ⟨_, u1, h1, -⟩ := bind_ok hk
      exact (Leak.abort_noOk _ _ _ _ _ h1).elim
  refine ⟨h, pre.trans (.of_eq htu.1), ?_⟩
  unfold eventDelta
  rw [htu.1]
  exact tags

end
end IsaWitness.Std.Leak.TypedMem
