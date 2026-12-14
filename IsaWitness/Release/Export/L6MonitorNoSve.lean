/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.S3CallSub
public import IsaWitness.ModelIface.Step.Export.L6MonitorWalk

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Regime
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof.S3V2Surge IsaWitness.Std.Cycle.Proof.S3V2CallSub
open IsaWitness.Std.Mem.Store IsaWitness.Std.Mem.ExclusiveMonitor
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false

def MonitorWalkV3 (W : Footprint) (sX : State) : Prop :=
  ∀ (s u m : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Cfg) (aligned : Bool) (size :
    Nat)
    (ad : AddressDescriptor), ExecInvW W sX s → InScope s va acc c → acc.acctype = .AccessType_GPR →
    u.regs = s.regs → u.mem = s.mem → AArch64_TranslateAddress va acc aligned size u = .ok ad m →
    dataVATraceV3 (eventDelta u m) = []

variable
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [hEl3 : IsaWitness.ModelIface.Arch.S3El3Traps.Facts]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [hSPr : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
    [hSU : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
    [hWP : IsaWitness.ModelIface.Step.S3WriteP.Facts]
    [hRA : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [hRC : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [hRM : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    [hRT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
    [hSec : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [hMH : IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [hSS : IsaWitness.ModelIface.Step.S3Straddle.Facts]
    [hSE : IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [hDA : IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    [hCS : IsaWitness.ModelIface.Step.S3CallSub.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [hMon : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.ExclusiveMonitor.Facts]

variable {W : Footprint} {sX s t : State} {va : BitVec 64} {n : Nat}

theorem setExclusive_noSve (walk3 : MonitorWalkV3 W sX) (hw : WriteFpOK W) (disj : W.Pairwise
  Exception.Disj)
    (mon : Loc.bBool .__ExclusiveMonitorSet ∈ W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : MemPremises sX) (inv : ExecInvW W sX s)
    (width : SizeOK n) (hr : AArch64_SetExclusiveMonitors va (n : Int) s = .ok () t) :
    ExecInvW W sX t ∧ EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] := by
  have args := memExclusiveArgs_gap va n disj ram mem inv
  have arg := args.1 mon (by
    change (n : Int) = 1 ∨ (n : Int) = 2 ∨ (n : Int) = 4 ∨ (n : Int) = 8 ∨ (n : Int) = 16
    unfold SizeOK at width; omega)
  have h := callSub_proved.setExclusive hw disj ha inv arg
  change RunOK2 _ _ _ (AArch64_SetExclusiveMonitors va n s) at h
  rw [hr] at h
  obtain ⟨_, m, c, eq, bound, scope, memory, sec⟩ := arg
  have hmn : m = n := by omega
  subst m
  have inv1 := execInvW_setExclusiveMonitor' disj mon inv
  rw [hMon.setExclusiveMonitors_run, setMonitor] at hr
  have wrote : writeReg Register.__ExclusiveMonitorSet true s = .ok () (monitorSetState s) := rfl
  rw [bind_okS wrote] at hr
  obtain ⟨ad, u, pre, tags, tags3, hk⟩ := monitorAddress_traceV3
    (fun cut m ad => walk3 _ cut m va _ c _ n ad inv1 scope rfl) scope memory sec bound hr
  have htu : t = u := by cases hk; rfl
  subst htu
  exact ⟨h, pre, noSveData_of_traceEq (tags3.trans tags.symm), tags3⟩

theorem exclusivePass_noSve {b : Bool} (walk3 : MonitorWalkV3 W sX) (hw : WriteFpOK W)
    (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : MemPremises sX) (inv : ExecInvW W sX s)
    (width : SizeOK n) (hr : AArch64_ExclusiveMonitorsPass va (n : Int) s = .ok b t) :
    ExecInvW W sX t ∧ EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] := by
  have args := memExclusiveArgs_gap va n hw.2.1 ram mem inv
  have arg := args.2 (by
    change (n : Int) = 1 ∨ (n : Int) = 2 ∨ (n : Int) = 4 ∨ (n : Int) = 8 ∨ (n : Int) = 16
    unfold SizeOK at width; omega)
  have h := callSub_proved.exclusivePass hw ha inv arg
  change RunOK2 _ _ _ (AArch64_ExclusiveMonitorsPass va n s) at h
  rw [hr] at h
  obtain ⟨m, c, eq, bound, scope, memory, sec⟩ := arg
  have hmn : m = n := by omega
  subst m
  rw [hMon.exclusiveMonitorsPass_run, passMonitor] at hr
  obtain ⟨ad, u, pre, tags, tags3, hk⟩ := monitorAddress_traceV3
    (fun cut m ad => walk3 _ cut m va _ c _ n ad inv scope rfl) scope memory sec bound hr
  have htu : t.events = u.events ∧ t.tags = u.tags := by
    cases hF : IsFault ad
    · simp only [hF, Bool.false_eq_true, ite_false] at hk
      have hk' : passAt ad u = .ok b t := hk
      rw [hMon.passAt_run] at hk'
      dsimp only at hk'
      split at hk' <;> (cases hk'; exact ⟨rfl, rfl⟩)
    · simp only [hF, ite_true] at hk
      obtain ⟨_, u1, h1, -⟩ := bind_ok_elim hk
      exact (Leak.abort_noOk _ _ _ _ _ h1).elim
  refine ⟨h, pre.trans (.of_eq htu.1), noSveData_of_traceEq ?_, ?_⟩
  · unfold eventDelta; rw [htu.1]; exact tags3.trans tags.symm
  · unfold eventDelta; rw [htu.1]; exact tags3

end IsaWitness.Std.Leak.TypedMem
