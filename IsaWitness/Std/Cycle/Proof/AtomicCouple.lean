/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.AtomicCasAligned
public import IsaWitness.Std.UserView.Leak.Internal.Leak.AtomicWriteLog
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

theorem coupleCAS {W : Footprint} {sX s t : State} {va : BitVec 64} {c : Cfg}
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
    (hr : (Mem.Call.atomic va cmp op acc).run s = .ok old t)
    {H : Handler} {f g : State} {k : BitVec (8*n) → Prog}
    (flat : H (.mem (.atomic va cmp op acc)) f = .ok old g)
    (next : CutCoupled H plainAccsR atomicWritesR (k old) t g) :
    CutCoupled H plainAccsR atomicWritesR (.call (fun _ => .mem (.atomic va cmp op acc)) k) s f := by
  refine CutCoupled.call_ok (v := old) (t := t) flat hr ?_ next
  have cut := (cas_aligned_cutV3 ram mem host wb sep inv a scope atom mso le aligned chunks inj low cas hr).2
  have h := cas_log f.regs va acc cmp op old cas
  dsimp only at h
  rw [show plainAccsR _ _ _ = _ from congrArg Prod.fst h,
      show atomicWritesR _ _ _ = _ from congrArg Prod.snd h]
  split at cut <;> rename_i he <;> simp only [he, ↓reduceIte] <;> exact cut.1

end
end IsaWitness.Std.Leak.TypedMem

