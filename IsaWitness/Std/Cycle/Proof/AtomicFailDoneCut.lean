/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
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

theorem atomicFail_doneCut {W : Footprint} {sX s t : State} {va : BitVec 64} {c : Cfg}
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
    (cas : acc.modop = .MemAtomicOp_CAS) (ne : cmp ≠ old)
    (hr : (Mem.Call.atomic va cmp op acc).run s = .ok old t) :
    MemDoneCut s t [(false, va, n)] [] := by
  have mte := (memPremises_of_execInvW ram inv mem).noMTE2
  obtain ⟨v, u, hu, post⟩ := Mem.atomicCallPlan_holds s va acc c n cmp op scope atom mte mso le a.width aligned chunks
  rw [hr] at hu
  cases hu
  refine atomicFail_doneCut_of_events scope.cfg atom.gpr (descDisjoint_at_call sep inv) post
    (by simp [cas, Atomic.result, ne]) ?_
  obtain ⟨pref, trace⟩ := atomic_trace_at_call va cmp op acc a.el0 (.inl atom.gpr) s t old mte mso
    inv.1.1.1.1.off.speIdle (fun u m ad hr hm tr hf => by
      obtain ⟨hp, he, -, mm⟩ := a.walk_trace_size ram inv wb (controls ram inv host) _ _ u m ad hr hm tr hf
      exact ⟨hp, he, mm⟩) hr
  refine ⟨pref, fun b => ?_⟩
  have failed : atomicCmpFail acc.modop cmp old = true := by simp [cas, atomicCmpFail, ne]
  simp only [runBytes, trace, failed, ↓reduceIte, Atomic.narrowWord, tb_ab]
end
end IsaWitness.Std.Leak.TypedMem

