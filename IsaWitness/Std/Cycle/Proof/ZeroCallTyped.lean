/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1NonMem
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Lift
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleExplicitV2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischarge
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallPure
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSysCore
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSysFrames.F03
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleWalkNoExplicit
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleWalkTranslate
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleTranslateAux
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.Translate
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.Oracle
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.Descriptor
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.MPAM
import IsaWitness.Std.Arch.Memory.Internal.StoreProof
import IsaWitness.Std.Kit.SysTableCore
import IsaWitness.Std.Model.Closure.Core.Defs
import IsaWitness.Std.Kit.LoadStore.RegOffset
import IsaWitness.Std.Arch.Exception.Feat
import IsaWitness.Std.Model.Regime
import IsaWitness.Std.Arch.Translate.Internal.L2.TopFrame

public import IsaWitness.Std.Cycle.Proof.ZeroOpsPrefix
public import IsaWitness.Std.Cycle.Proof.ZeroMemTyped
public import IsaWitness.Std.UserView.Leak.Internal.Leak.NoSveTraceEq
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1DcZva
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import IsaWitness.Std.Cycle.Proof.S3PacKeyed

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 40000

/-- DC ZVA writes are classified as cache operations. The event log can grow
even when both projections of explicit data accesses are empty. -/
public theorem dcZva_typed {W : Footprint} {sX s t : State} {x : BitVec 5}
    (gap : GapCtx W sX) (inv : ExecInvW W sX s)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (h : (Call.userSys (.dcZva x)).run s = .ok () t) :
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧ NoSveData s t ∧
      runBytesV3 s t = [] ∧ runBytes s t = [] := by
  obtain ⟨_, _, _, _, _, _, tme⟩ := zero_controls gap inv host
  have hc : AArch64_CheckSystemAccess 1#2 3#3 7#4 4#4 1#3 x 0#1 s = .ok () s :=
    SysTable.checkSystemAccess_off _ _ _ _ _ _ _ s tme
  change (AArch64_CheckSystemAccess 1#2 3#3 7#4 4#4 1#3 x 0#1 >>= fun _ =>
    execute_aarch64_instrs_system_sysops false 4 7 1 3 1 x.toNat) s = .ok () t at h
  have h' := bind_ok_val () h (fun a u hx => by rw [hc] at hx; cases hx; exact ⟨rfl, rfl⟩)
  have h'' : (ArmFull.readReg Register.PSTATE >>= fun ps =>
      DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc ps.EL 1#2 3#3 7#4 1#3 4#4 x.toNat : SailM Unit) s = .ok () t := h'
  have hleaf := bind_ok_val s.regs.PSTATE h'' (fun _ _ he => by cases he; exact ⟨rfl, rfl⟩)
  obtain ⟨u, v, hr, hm, he, _, hz⟩ :=
    zeroOps_prefix _ _ _ _ _ _ x s t inv.1.1.1.1.user.el0 hleaf
  obtain ⟨hp, hd, hn⟩ := memZero_typed gap inv host hr hm hz
  have hdelt : eventDelta s t = eventDelta u t := by simp [eventDelta, he]
  have hv : dataVATraceV3 (eventDelta s t) = [] := hdelt.symm ▸ hd
  have ns : NoSveData s t := by unfold NoSveData; rw [hdelt]; exact hn
  refine ⟨(EventsPrefix.of_eq he).trans hp, hv, ns, ?_, ?_⟩
  · rw [runBytesV3, hv]; rfl
  · rw [runBytes, ← noSveData_iff_traceEq.mp ns, hv]; rfl

end IsaWitness.Std.Leak

