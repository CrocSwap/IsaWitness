/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6ReadWalk
public import IsaWitness.Release.Export.L6MonitorNoSve
public import IsaWitness.ModelIface.Step.Export.L6ReadControls

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Cycle.Proof.S3V2Surge
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false
variable [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]

theorem monitorWalkV3_ready {W : Footprint} {sX : State} (ram : DataMemoryBacked sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20) : MonitorWalkV3 W sX :=
      by
  intro s u m va acc c aligned size ad inv hs gpr hr hm hrun
  have ctrl := readControls ram inv host
  have hmem : memOf u = memOf s := by unfold memOf; rw [hm]
  have hu : InScope u va acc c :=
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.inScope_same_regs_mem hs hr hm
  obtain ⟨ad', m', he, alt, halt, evs, _, hframe, hlog⟩ :=
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts.translateAddress hu
      (.inl gpr) aligned size
  rw [hrun] at he
  cases he
  obtain ⟨_, hng⟩ := walkEventsOfRegs (s := s) ctrl hr hs.el0 (size := size) hrun
  have nf : (accessOf acc aligned).fetch = false := by unfold accessOf; rw [gpr]; rfl
  have hev : eventDelta u m = evs := by
    apply eventDelta_of_append
    have eq := hframe.2.2.1
    unfold leafBase at eq
    have hnf : (acc.acctype == AccessType.AccessType_IFETCH) = false := by rw [gpr]; rfl
    split at eq
    · simpa only [regsAt, hnf, Bool.false_eq_true, ↓reduceIte] using eq
    · exact eq
  rw [hmem] at halt hlog
  refine Sve.quiet hng ?_
  rw [hev]
  rintro _ h pa n v k tag rfl
  have hd := read_in_walk halt hlog h
  have hb := takenInv_walkBacked' ram inv.1.1.2.2.2.2.2 hs.cfg
    (inv.1.1.2.2.2.2.1 va) nf pa hd 0 (by decide)
  exact beq_eq_false_iff_ne.mp (Bool.or_eq_false_iff.mp hb.2).1

variable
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
    [hSS : IsaWitness.ModelIface.Step.S3Straddle.Facts]
    [hSE : IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [hDA : IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    [hCS : IsaWitness.ModelIface.Step.S3CallSub.Facts]
    [hMon : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.ExclusiveMonitor.Facts]

/-- `setExclusive_noSve` without the walk callback. -/
theorem setExclusive_noSve_ready {W : Footprint} {sX s t : State} {va : BitVec 64} {n : Nat}
    (hw : WriteFpOK W) (disj : W.Pairwise Exception.Disj)
    (mon : Loc.bBool .__ExclusiveMonitorSet ∈ W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : Mem.Store.MemPremises sX) (inv : ExecInvW W sX s)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (width : SizeOK n) (hr : AArch64_SetExclusiveMonitors va (n : Int) s = .ok () t) :
    ExecInvW W sX t ∧ EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] :=
  setExclusive_noSve (monitorWalkV3_ready ram host) hw disj mon ha ram mem inv width hr

/-- `exclusivePass_noSve` without the walk callback. -/
theorem exclusivePass_noSve_ready {W : Footprint} {sX s t : State} {va : BitVec 64} {n : Nat} {b :
  Bool}
    (hw : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : Mem.Store.MemPremises sX) (inv : ExecInvW W sX s)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (width : SizeOK n) (hr : AArch64_ExclusiveMonitorsPass va (n : Int) s = .ok b t) :
    ExecInvW W sX t ∧ EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] :=
  exclusivePass_noSve (monitorWalkV3_ready ram host) hw ha ram mem inv width hr


theorem monitors_noSve {W : Footprint} {sX s : State} {va : BitVec 64} {n : Nat}
    (hw : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : Mem.Store.MemPremises sX) (inv : ExecInvW W sX s)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (width : SizeOK n) :
    (∀ t, Loc.bBool .__ExclusiveMonitorSet ∈ W →
      AArch64_SetExclusiveMonitors va (n : Int) s = .ok () t →
      ExecInvW W sX t ∧ EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = []) ∧
    (∀ b t, AArch64_ExclusiveMonitorsPass va (n : Int) s = .ok b t →
      ExecInvW W sX t ∧ EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = []) :=
  ⟨fun _ mon => setExclusive_noSve_ready hw hw.2.1 mon ha ram mem inv host width,
   fun _ _ => exclusivePass_noSve_ready hw ha ram mem inv host width⟩

end IsaWitness.Std.Leak.TypedMem
