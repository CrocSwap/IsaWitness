/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.CallBacking
public import IsaWitness.Std.Cycle.Proof.AtomicCasCut
public import IsaWitness.Std.UserView.Leak.Internal.Leak.AtomicLaneZero
import all IsaWitness.Std.Cycle.Proof.S3AtomicCall
import all IsaWitness.Std.Arch.Memory.Internal.StoreProof
import all IsaWitness.Std.Arch.Memory.Internal.StoreUnaligned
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

theorem atomic_lanes {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n : Nat}
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (aligned : IsAligned__1 va (n : Int) = true)
    (cfg : cfgAt s va = some c) (atom : Atomic.AtomicAcc acc)
    (alt : Alt) (ha : alt ∈ (translate c (memOf s) (accessOf acc true) va).alts)
    (pa : Nat) (a : Attrs) (g p : Bool) (ok : alt.outcome = .ok pa a g p) (i : Nat) (hi : i < n) :
    (pa + i) / 4096 = pa / 4096 ∧ el0ReadPA? s (va + BitVec.ofNat 64 i) = some (pa + i) := by
  refine ⟨IsaWitness.Std.Cycle.Proof.page_of_quantity width (inQuantity16_of_aligned1 width aligned) ha ok i hi, ?_⟩
  have zero := atomic_lane_zero cfg atom ha ok
  have al : va.toNat % n = 0 := by
    cases h : isAligned va n with
    | false => rw [isAligned1_false va n width h] at aligned; contradiction
    | true => exact beq_iff_eq.mp h
  cases tr : okResult (translate c (memOf s) readAccess va) with
  | none =>
    unfold readAccess at tr
    simp [el0ReadPA?, cfg, tr] at zero
  | some pair =>
    obtain ⟨base, u⟩ := pair
    have eq : base = pa := by
      unfold readAccess at tr
      simpa [el0ReadPA?, cfg, tr] using zero
    subst base
    obtain ⟨cfg', lane⟩ := translateLane width s va c readAccess cfg al pa u tr i hi
    unfold readAccess at lane
    simp [el0ReadPA?, cfg', lane]

theorem cas_aligned_cutV3 {W : Footprint} {sX s t : State} {va : BitVec 64} {c : Cfg}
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
    (cas : acc.modop = .MemAtomicOp_CAS)
    (hr : (Mem.Call.atomic va cmp op acc).run s = .ok old t) :
    (∀ i < n, el0ReadByte? s (va + BitVec.ofNat 64 i) = some (old.extractLsb' (8 * i) 8)) ∧
    if cmp = old then
      MemFaultCutV3 s t [(false, va, n), (true, va, n)]
        (accBytes [(false, va, n), (true, va, n)]).length (byteWrites va op n)
    else MemFaultCutV3 s t [(false, va, n)] (accBytes [(false, va, n)]).length [] := by
  exact cas_cutV3 ram mem host wb sep inv a scope atom mso le aligned chunks (backed_at_call inv ram) inj low
    (atomic_lanes a.width aligned scope.cfg atom) cas hr

end
end IsaWitness.Std.Leak.TypedMem

