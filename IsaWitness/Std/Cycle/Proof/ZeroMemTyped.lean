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

public import IsaWitness.Std.Cycle.Proof.ZeroWalkTyped
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1DcZva
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import IsaWitness.Std.Cycle.Proof.S3PacKeyed

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 40000

/-- Allow arbitrary oracle bookkeeping before the cache operation. -/
public theorem memZero_typed {W : Footprint} {sX s0 s t : State} {x : BitVec 64}
    (gap : GapCtx W sX) (inv : ExecInvW W sX s0)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (hr : s.regs = s0.regs) (hm : s.mem = s0.mem)
    (h : AArch64_MemZero x .CacheType_Data s = .ok () t) :
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧ NoSveData s t := by
  obtain ⟨tlb, rme, reg, mde, hde, mte, tme⟩ := zero_controls gap inv host
  unfold AArch64_MemZero at h
  obtain ⟨dz, s1, o1, h1⟩ := bind_ok_elim h
  rw [readReg_ok o1] at h1
  dsimp only at h1
  obtain ⟨_, s2, o2, h2⟩ := bind_ok_elim h1
  rw [(assert_ok_elim _ _ o2).2] at h2
  obtain ⟨w1, s3, o3, h3⟩ := bind_ok_elim h2
  obtain ⟨hw1, hs3⟩ := haveMTE2Ext_false (by rw [hr]; exact mte) o3
  subst hw1
  rw [hs3] at h3
  try dsimp only at h3
  simp only [Bool.false_eq_true, ↓reduceIte] at h3
  have hnt : (BEq.beq CacheType.CacheType_Data CacheType.CacheType_Tag ||
      BEq.beq CacheType.CacheType_Data CacheType.CacheType_Data_Tag) = false := by decide
  have hd : (BEq.beq CacheType.CacheType_Data CacheType.CacheType_Data ||
      BEq.beq CacheType.CacheType_Data CacheType.CacheType_Data_Tag) = true := by decide
  obtain ⟨acc, s5, o5, h5⟩ := bind_ok_elim h3
  obtain ⟨hk, hel, hr5, hm5, he5⟩ := createAccDescDCZero_ok _ _ s s5 acc
    (by rw [hr]; exact tme) (by rw [hr]; exact inv.1.1.1.1.user.el0) o5
  simp only [hnt, hd, Bool.false_eq_true, ↓reduceIte] at h5
  have desc : DcVa.DcZeroDesc s0.regs acc := ⟨s, s5, hr, o5⟩
  have off := fun (va : BitVec 64) (size : Int) =>
    cache_no_gic (size := size) (dataMemoryBacked_of_gapCtx gap) inv
      (DcVa.dcZero_scope gap inv va acc desc).choose_spec.1
  obtain ⟨hp, hdv, ns⟩ := dataMemZero_V3T s0 tlb rme reg mde hde mte tme _ _ acc _ hk hel
    (off _ _) s5 t (hr5.trans hr) (hm5.trans hm) h5
  have hdel : eventDelta s t = eventDelta s5 t := by simp [eventDelta, he5]
  exact ⟨(EventsPrefix.of_eq he5).trans hp, hdel.symm ▸ hdv, by unfold NoSveData; rw [hdel]; exact ns⟩

end IsaWitness.Std.Leak

