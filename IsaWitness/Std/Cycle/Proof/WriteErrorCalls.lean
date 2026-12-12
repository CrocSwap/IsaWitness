/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.BtiErrorCalls
import all IsaWitness.Std.Cycle.Proof.S3El3Traps.Defs
import all IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScoped
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S3WithWriteV2
import all IsaWitness.Std.Base.Schema.Defs
public import IsaWitness.Std.Cycle.Proof.EntryExecCases
public import IsaWitness.Std.Cycle.Proof.RetryTailProjection
public import IsaWitness.Std.Release.Premises.SvcHost
import all IsaWitness.Std.Cycle.Stmt.S3ScopedV1
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.Proof.S3ScopedV2
import all IsaWitness.Std.Cycle.Proof.S3PartTakenScopedCfgDefs
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
public import IsaWitness.Std.Cycle.Proof.WriteProjection
public import IsaWitness.Std.Cycle.Proof.WriteRelease
public import IsaWitness.Std.Cycle.Proof.S3GapWriteV2
import all IsaWitness.Std.Cycle.Proof.S3GapStoreArgs
import all IsaWitness.Std.Cycle.Proof.S3GapStraddleArgs
import all IsaWitness.Std.Cycle.Proof.S3ReadyExec
import all IsaWitness.Std.Cycle.Proof.S3GapCtx
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3MemPremises
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.Proof.S3CensusFp
import all IsaWitness.Std.Cycle.Proof.S3WaitHintBase
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Std.Release
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

theorem writeV2_projection {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX)
    (hM : Mem.Store.MemPremises sX) (hi : ExecInvP W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {v : BitVec (n * 8)}
    (hq : WithWriteV2 @PartTakenQ Mem.security0 Mem.tmeFlag u (.mem (.write va n acc v))) :
    RunOK2 (ExecInvP W sX) (fun t => projRegs t = projRegs sX) (TakenRegs sX) (Mem_set va n acc v u) := by
  have hI := hi.1
  by_cases old : PartTakenQ u (.mem (.write va n acc v))
  · exact write_projection hW ha64 hB hi
      (memWritePremise_of_writeQ_any hW ha64 hB hM hI v (writeQ_of hI old))
  obtain ⟨simd, rel, _, _, ex, _⟩ := (Stlur.delta (u := u) (a := acc) va v hq).mp old
  have q := Stlur.writeQV2_of (a := acc) (n := n) hI hq
  cases halves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8)
  · exact write_projection hW ha64 hB hi
      (Stlur.releaseNoHalves hB hM hI v q ex (by rw [rel, Bool.or_true]) halves)
  · simp only [Bool.and_eq_true, beq_iff_eq] at halves
    obtain ⟨⟨_, rfl⟩, al⟩ := halves
    obtain ⟨c, scope, mem, eight, _, little, first, second⟩ :=
      Stlur.releaseHalvesArgs hB hM hI q simd al
    obtain ⟨_, _, _, _, _, _, _, _, _, _, wr, _, atomic, rcw, _⟩ := q
    have hw := (execInv_iff.1 (execInvW_iff.1 hI).1).1
    have strong := memSetReleaseHalves_runOK2 hW ha64 hB hI scope rel wr ex atomic rcw mem eight simd little v first second
    rcases Translate.Proof.releaseHalvesWith scope rel ex atomic rcw mem eight simd little v first second
        (abort_projection_terminal hw (by rw [simd]; rfl)) with ⟨t, ok, hr⟩ | ⟨t, bad, ep, proj⟩
    · rw [ok] at strong ⊢
      exact (runOK2_ok () t).2 ⟨strong, by rw [hr]; exact hi.2⟩
    · rw [bad]
      exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; simp [IsExceptionTaken],
        by simp only [IsExceptionTaken, ite_true]; exact fun _ => ⟨ep, proj.trans (projRegs_of_execInvP hi)⟩⟩

theorem storeErrorCalls {W : Footprint} {r : State} (hw : WriteFpOK W)
    (ha : r.regs.PSTATE.nRW = 0#1) (hb : DataMemoryBacked r) (mem : Mem.Store.MemPremises r)
    (term : ∀ {α : Type}, Call α → Prop) :
    ErrorCalls W [.write, .writeP, .writePO] r @term := by
  intro α a u hk hi hq
  cases a with
  | mem op =>
    cases op with
    | write va n acc v =>
      have h := writeV2_projection (va := va) (v := v) (acc := acc) hw ha hb mem hi hq.scope
      exact ⟨fun _ => h, fun _ => runOK2_is_mono (fun _ _ => trivial) h⟩
    | writeP va n acc pair v =>
      have q : PartTakenQ u (.mem (.writeP va n acc pair v)) := hq.scope
      have h := writePair_projection hw ha hb hi
        (memWritePPremise_of_writePQ_any (va := va) hw ha hb mem hi.1 v (writePQ_of hi.1 q))
      exact ⟨fun _ => h, fun _ => runOK2_is_mono (fun _ _ => trivial) h⟩
    | writePO va n acc pair high v =>
      have q : PartTakenQ u (.mem (.writePO va n acc pair high v)) := hq.scope
      exact (writePO_absurd q).elim
    | _ => simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hk
  | _ => simp [Call.kind] at hk

theorem writeErrorCalls {W : Footprint} {r : State} (hw : WriteFpOK W)
    (ha : r.regs.PSTATE.nRW = 0#1) (hb : DataMemoryBacked r) (mem : Mem.Store.MemPremises r)
    (term : ∀ {α : Type}, Call α → Prop) :
    ErrorCalls W [.write] r @term :=
  ErrorCalls.subset (ks := [.write, .writeP, .writePO]) (storeErrorCalls hw ha hb mem @term) (by simp)

theorem writePairErrorCalls {W : Footprint} {r : State} (hw : WriteFpOK W)
    (ha : r.regs.PSTATE.nRW = 0#1) (hb : DataMemoryBacked r) (mem : Mem.Store.MemPremises r)
    (term : ∀ {α : Type}, Call α → Prop) :
    ErrorCalls W [.writeP] r @term :=
  ErrorCalls.subset (ks := [.write, .writeP, .writePO]) (storeErrorCalls hw ha hb mem @term) (by simp)

theorem storeErrorCalls_of_gapCtx {W : Footprint} {r : State} (hw : WriteFpOK W)
    (ctx : GapCtx W r) (term : ∀ {α : Type}, Call α → Prop) :
    ErrorCalls W [.write, .writeP, .writePO] r @term := by
  obtain ⟨_, _, _, _, _, _, _, H, reach⟩ := ctx.reach
  obtain ⟨_, back, a64, _⟩ := reachExec_execInv H reach
  exact storeErrorCalls hw a64 back (memPremises_reachExec H reach H.memCfg) @term

end
end IsaWitness.Std.Cycle.Proof
