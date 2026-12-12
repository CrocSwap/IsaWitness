/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.TypedAtomicWriteTrace
public import IsaWitness.Std.Cycle.Proof.AtomicFailDoneCut
public import IsaWitness.Std.UserView.Leak.Internal.Leak.AtomicSuccessFrame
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

theorem atomicSuccess_doneCutV3 {W : Footprint} {sX s t : State} {va : BitVec 64} {c : Cfg}
    {n : Nat} {acc : AccessDescriptor} {cmp op old v : BitVec (8*n)}
    (ram : DataMemoryBacked sX) (mem : MemPremises sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (wb : WBMap sX) (sep : DescDisjoint sX) (inv : ExecInvW W sX s)
    (a : Access va n acc true) (scope : InScope s va acc c) (atom : Atomic.AtomicAcc acc)
    (mso : featureAt s.regs .FEAT_MTE_STORE_ONLY = false)
    (le : LdstKit.bigEnd s.regs = false) (aligned : IsAligned__1 va (n : Int) = true)
    (chunks : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp ∧
        Atomic.DataChunk (applyUpdate c.ee s.mem alt.update) pa n)
    (backed : DataMemoryBacked s)
    (inj : El0PAInjOn s (fun y => y.toNat ∈ (List.range n).map (va.toNat + ·)))
    (low : va.toNat + n ≤ 2^55)
    (lanes : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p → ∀ i < n, (pa + i) / 4096 = pa / 4096 ∧
        el0ReadPA? s (va + BitVec.ofNat 64 i) = some (pa + i))
    (success : Atomic.result acc.modop old cmp op = (false, v))
    (hr : (Mem.Call.atomic va cmp op acc).run s = .ok old t) :
    MemFaultCutV3 s t [(false, va, n), (true, va, n)]
      (accBytes [(false, va, n), (true, va, n)]).length (byteWrites va v n) := by
  have mte := (memPremises_of_execInvW ram inv mem).noMTE2
  obtain ⟨_, _, hu, post⟩ := Mem.atomicCallPlan_holds s va acc c n cmp op scope atom mte mso le a.width aligned chunks
  rw [hr] at hu
  cases hu
  obtain ⟨pref, eq, tr⟩ := atomic_trace_both ram mem host wb inv a atom mso hr
  have hw : atomicCmpFail acc.modop cmp old = false := by
    have bridge : atomicCmpFail acc.modop cmp old = (Atomic.result acc.modop old cmp op).1 := by
      cases acc.modop <;> rfl
    rw [bridge, success]
  have trace : runBytes s t = accBytes [(false, va, n), (true, va, n)] := by
    rw [runBytes, tr, hw, ite_eq_right (by decide), tb_cons, ab_cons, tb_ab, tb_ab]
  refine ⟨⟨pref, Nat.le_refl _, ?_, ?_, atomicSuccess_frame scope.cfg atom backed
    (descDisjoint_at_call sep inv) inj low lanes post success⟩, ?_⟩
  · intro b; rw [trace, List.take_length]
  · rw [List.take_length, ab_cons, writeVAs_split, writeVAs_accBytes_read, writeVAs_accBytes_write]
    simp [byteWrites]
  · intro b
    rw [runBytesV3, eq, List.take_length]
    exact Iff.of_eq (congrArg (fun xs => b ∈ xs) trace)
end
end IsaWitness.Std.Leak.TypedMem

