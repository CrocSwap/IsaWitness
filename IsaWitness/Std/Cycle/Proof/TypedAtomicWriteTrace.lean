/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.AtomicWalkSizeV3
public import IsaWitness.Std.UserView.Leak.Internal.Leak.AtomicTraceAtCallV3
public import IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutV3Defs
public import IsaWitness.Std.Cycle.Proof.AtomicWalkSize
public import IsaWitness.Std.Cycle.Proof.FlatDescRead
public import IsaWitness.Std.UserView.Leak.Internal.Leak.AtomicTraceAtCall
public import IsaWitness.Std.UserView.Leak.Internal.Leak.AtomicFailFrame
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1R
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischarge
import all IsaWitness.Std.Cycle.Proof.S3TypedSingleBytes
import all IsaWitness.Std.Arch.Memory.Internal.Atomic
import all IsaWitness.Std.Arch.Translate.Defs.Run
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false
public section

variable {W : Footprint} {sX s t : State} {va : BitVec 64}
    {n : Nat} {acc : AccessDescriptor} {cmp op old : BitVec (8*n)}
    (ram : DataMemoryBacked sX) (mem : MemPremises sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (wb : WBMap sX) (inv : ExecInvW W sX s)
    (a : Access va n acc true) (atom : Atomic.AtomicAcc acc)
    (mso : featureAt s.regs .FEAT_MTE_STORE_ONLY = false)
include ram mem host wb inv a atom mso

theorem atomic_trace_both (hr : (Mem.Call.atomic va cmp op acc).run s = .ok old t) :
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = dataVATraceV2 (eventDelta s t) ∧
    dataVATraceV2 (eventDelta s t) = (some va.toNat, n, false) ::
      (if atomicCmpFail acc.modop cmp old then [] else [(some va.toNat, n, true)]) := by
  have mte := (memPremises_of_execInvW ram inv mem).noMTE2
  have spe := inv.1.1.1.1.off.speIdle
  have ctrl := controls ram inv host
  obtain ⟨pref, tr2⟩ := atomic_trace_at_call va cmp op acc a.el0 (.inl atom.gpr) s t old mte mso spe
    (fun u m ad h hm tr hf => by
      obtain ⟨hp, he, -, mm⟩ := a.walk_trace_size ram inv wb ctrl _ _ u m ad h hm tr hf
      exact ⟨hp, he, mm⟩) hr
  obtain ⟨-, tr3⟩ := atomic_trace_at_callV3 va cmp op acc (.inl atom.gpr) s t old mte mso spe
    (fun u m ad h hm tr hf => by
      obtain ⟨hp, he, -, mm⟩ := a.walk_trace_sizeV3 ram inv wb ctrl _ _ u m ad h hm tr hf
      exact ⟨hp, he, mm⟩) hr
  exact ⟨pref, tr3.trans tr2.symm, by rw [tr2, Atomic.narrowWord]⟩

theorem cas_write_trace (cas : acc.modop = .MemAtomicOp_CAS)
    (hr : (Mem.Call.atomic va cmp op acc).run s = .ok cmp t) :
    EventsPrefix s t ∧ runBytesV3 s t = runBytes s t ∧
    runBytes s t = accBytes [(false, va, n), (true, va, n)] := by
  obtain ⟨pref, eq, tr⟩ := atomic_trace_both ram mem host wb inv a atom mso hr
  refine ⟨pref, by rw [runBytesV3, eq, runBytes], ?_⟩
  have success : atomicCmpFail acc.modop cmp cmp = false := by simp [cas, atomicCmpFail]
  rw [runBytes, tr, success, ite_eq_right (by decide), tb_cons, ab_cons, tb_ab, tb_ab]
end
end IsaWitness.Std.Leak.TypedMem

