/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.TypedMemReach
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatMon
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatMon
import all IsaWitness.Std.Arch.Translate.Defs.L2.S1Top
import all IsaWitness.Std.Arch.Translate.Defs.L2.Igp
import all IsaWitness.Std.Arch.Translate.Defs.L2.Loop
import all IsaWitness.Std.Arch.Translate.Defs.Run
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatDefs
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveMonitorNoME
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSysCore
public import IsaWitness.Std.Arch.Translate.Internal.L2.TopAddr
public import IsaWitness.Std.Arch.Memory.Internal.StoreCross
public import IsaWitness.Std.Arch.Memory.Internal.StoreLocal
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatCore
public import IsaWitness.Std.Arch.Fetch.FetchWord
public import IsaWitness.Std.UserView.Fetch.Internal.ArchFactsProof.C2a
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatDefs
import all IsaWitness.Std.Arch.Memory.Defs.StoreStmt
import all IsaWitness.Std.Arch.Memory.Defs.StoreCross
import all IsaWitness.Std.Kit.Translate.Internal.View
import all IsaWitness.Std.Model.UserView.LocAlg
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveMonitorNoME
import all IsaWitness.Std.Arch.Memory.Internal.ExclusiveMonitor
import all IsaWitness.Std.Arch.Memory.Defs.ExclusiveMonitor
import all IsaWitness.Std.Kit.Memory.Internal.AccDescAtomicEL0
import all IsaWitness.Std.Kit.Memory.Internal.AccDesc
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSysCore

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.Std.Mem.Store IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor

open IsaWitness.Std.Leak.FlatMon
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false

public section

theorem monitorAddress_frame {s : State} {va : BitVec 64} {n : Nat} {op : MemOp} {C : Cfg} {α : Type}
    {next : AddressDescriptor → SailM α} {v : α} {t : State}
    (scope : InScope s va (monitorAccess op s) C) (memory : MemPremises s)
    (security : SecurityEncodingValid s.regs) (bound : n ≤ 16)
    (h : addressCheck op va n next s = .ok v t) :
    ∃ ad u, EventsPrefix s u ∧ u.tags = s.tags ∧ next ad u = .ok v t := by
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
    have atTranslation := inScope_same_regs_mem scope atCut.1 atCut.2.1
    obtain ⟨ad, u, ht, hk⟩ := bind_ok h
    obtain ⟨ad1,u1,hr,alt,_,evs,_,fr,_⟩ :=
      translateAddress atTranslation (.inl gpr) (IsAligned__1 va n) (n : Int)
    change AArch64_TranslateAddress va (monitorAccess op s) (IsAligned__1 va n) (n : Int) cut' = .ok ad u at ht
    rw [ht] at hr
    cases hr
    have base : ∀ R, leafBase acc R cut' = cut' := by
      intro R
      unfold leafBase
      split
      · unfold regsAt; rw [gpr]; rfl
      · rfl
    unfold acc at base
    rw [base] at fr
    exact ⟨_,_, (EventsPrefix.of_eq atCut.2.2.1).trans (.of_append fr.2.2.1),
      fr.2.2.2.2.2.2.trans atCut.2.2.2.2.2.2, hk⟩
  · obtain ⟨f, u1, -, h1⟩ := bind_ok h
    obtain ⟨_, u2, h3, -⟩ := bind_ok h1
    exact (Leak.abort_noOk va f _ _ _ h3).elim

theorem setExclusive_frame {s t : State} {va : BitVec 64} {n : Nat} {C : Cfg}
    (scope : InScope (monitorSetState s) va (monitorAccess .MemOp_LOAD (monitorSetState s)) C)
    (memory : MemPremises (monitorSetState s)) (security : SecurityEncodingValid (monitorSetState s).regs)
    (bound : n ≤ 16)
    (hrun : AArch64_SetExclusiveMonitors va (n : Int) s = .ok () t) :
    EventsPrefix s t ∧ t.tags = s.tags := by
  rw [setExclusiveMonitors_run, setMonitor] at hrun
  have wrote : writeReg Register.__ExclusiveMonitorSet true s = .ok () (monitorSetState s) := rfl
  rw [bind_okS wrote] at hrun
  obtain ⟨ad, u, pre, tags, hk⟩ := monitorAddress_frame scope memory security bound hrun
  have htu : t = u := by cases hk; rfl
  subst htu
  exact ⟨pre,tags⟩

theorem exclusivePass_frame {s t : State} {va : BitVec 64} {n : Nat} {C : Cfg} {b : Bool}
    (scope : InScope s va (monitorAccess .MemOp_STORE s) C)
    (memory : MemPremises s) (security : SecurityEncodingValid s.regs)
    (bound : n ≤ 16)
    (hrun : AArch64_ExclusiveMonitorsPass va (n : Int) s = .ok b t) :
    EventsPrefix s t ∧ t.tags = s.tags := by
  rw [exclusiveMonitorsPass_run, passMonitor] at hrun
  obtain ⟨ad, u, pre, tags, hk⟩ := monitorAddress_frame scope memory security bound hrun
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
  exact ⟨pre.trans (.of_eq htu.1),htu.2.trans tags⟩

end
end IsaWitness.Std.Leak.TypedMem
