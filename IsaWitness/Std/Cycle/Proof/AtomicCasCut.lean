/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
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

theorem cas_cutV3 {W : Footprint} {sX s t : State} {va : BitVec 64} {c : Cfg}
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
    (backed : DataMemoryBacked s)
    (inj : El0PAInjOn s (fun y => y.toNat ∈ (List.range n).map (va.toNat + ·)))
    (low : va.toNat + n ≤ 2^55)
    (lanes : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p → ∀ i < n, (pa + i) / 4096 = pa / 4096 ∧
        el0ReadPA? s (va + BitVec.ofNat 64 i) = some (pa + i))
    (cas : acc.modop = .MemAtomicOp_CAS)
    (hr : (Mem.Call.atomic va cmp op acc).run s = .ok old t) :
    (∀ i < n, el0ReadByte? s (va + BitVec.ofNat 64 i) = some (old.extractLsb' (8 * i) 8)) ∧
    if cmp = old then
      MemFaultCutV3 s t [(false, va, n), (true, va, n)]
        (accBytes [(false, va, n), (true, va, n)]).length (byteWrites va op n)
    else MemFaultCutV3 s t [(false, va, n)] (accBytes [(false, va, n)]).length [] := by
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
  · split
    · rename_i eq
      exact atomicSuccess_doneCutV3 ram mem host wb sep inv a scope atom mso le aligned chunks
        backed inj low lanes (by simp [cas, Atomic.result, eq]) hr
    · rename_i ne
      exact atomicFail_doneCutV3 ram mem host wb sep inv a scope atom mso le aligned chunks cas ne hr
end
end IsaWitness.Std.Leak.TypedMem

