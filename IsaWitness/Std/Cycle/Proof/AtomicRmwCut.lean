/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.AtomicCasAligned
public import IsaWitness.Std.UserView.Leak.Internal.Leak.NoSveTraceEq
public import IsaWitness.Std.Cycle.Proof.AtomicSuccessDoneCut
public import IsaWitness.Std.Cycle.Proof.AtomicFailDoneCutV3
public import IsaWitness.Std.UserView.Leak.Internal.Leak.AtomicOldBytes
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

/-- For unconditional read-modify-write operations the second trace entry is
the write of the computed value. GCSSS1, like CAS, can suppress the write. -/
theorem rmw_aligned_cutV3 {W : Footprint} {sX s t : State} {va : BitVec 64} {c : Cfg}
    {n : Nat} {acc : AccessDescriptor} {cmp op old : BitVec (8*n)}
    (ram : DataMemoryBacked sX) (mem : MemPremises sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (wb : WBMap sX) (sep : DescDisjoint sX) (inv : ExecInvW W sX s)
    (a : Access va n acc true) (scope : InScope s va acc c) (atom : Atomic.AtomicAcc acc)
    (mso : featureAt s.regs .FEAT_MTE_STORE_ONLY = false)
    (le : LdstKit.bigEnd s.regs = false) (aligned : IsAligned__1 va (n : Int) = true)
    (chunks : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp ∧
        Atomic.DataChunk (applyUpdate c.ee s.mem alt.update) pa n)
    (inj : El0PAInjOn s (fun y => y.toNat ∈ (List.range n).map (va.toNat + ·)))
    (low : va.toNat + n ≤ 2^55)
    (unconditional : acc.modop ≠ .MemAtomicOp_CAS ∧ acc.modop ≠ .MemAtomicOp_GCSSS1)
    (hr : (Mem.Call.atomic va cmp op acc).run s = .ok old t) :
    (∀ i < n, el0ReadByte? s (va + BitVec.ofNat 64 i) = some (old.extractLsb' (8 * i) 8)) ∧
    NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [(some va.toNat, n, false), (some va.toNat, n, true)] ∧
    MemFaultCutV3 s t [(false, va, n), (true, va, n)]
      (accBytes [(false, va, n), (true, va, n)]).length (byteWrites va (Atomic.result acc.modop old cmp op).2 n) := by
  have lanes := atomic_lanes a.width aligned scope.cfg atom
  constructor
  · have mte := (memPremises_of_execInvW ram inv mem).noMTE2
    obtain ⟨_, _, hu, post⟩ := Mem.atomicCallPlan_holds s va acc c n cmp op scope atom mte mso le a.width aligned chunks
    rw [hr] at hu
    cases hu
    refine atomicOld_bytes scope.cfg atom.gpr (descDisjoint_at_call sep inv) post ?_
    intro alt ha pa attrs ng gp ok i hi
    refine ⟨?_, (lanes alt ha pa attrs ng gp ok i hi).2⟩
    obtain ⟨_, _, _, _, ho, good⟩ := chunks alt ha
    rw [ok] at ho
    cases ho
    exact good.1 i hi
  obtain ⟨_, eq, trace⟩ := atomic_trace_both ram mem host wb inv a atom mso hr
  have success : atomicCmpFail acc.modop cmp old = false := by
    obtain ⟨nc, ng⟩ := unconditional
    cases h : acc.modop <;> first | rfl | exact (nc h).elim | exact (ng h).elim
  refine ⟨noSveData_of_traceEq eq, ?_, ?_⟩
  · rw [eq, trace, success]; rfl
  · have result : Atomic.result acc.modop old cmp op = (false, (Atomic.result acc.modop old cmp op).2) := by
      rw [← success]
      cases acc.modop <;> rfl
    exact atomicSuccess_doneCutV3 ram mem host wb sep inv a scope atom mso le aligned chunks
      (backed_at_call inv ram) inj low lanes result hr

end
end IsaWitness.Std.Leak.TypedMem
