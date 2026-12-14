/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Proof.S3V2.Defs

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor
open IsaWitness.Std.Forms.Branch IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Std.Cycle.Proof.S3V2CallDispatch
set_option autoImplicit false
set_option linter.unusedSectionVars false

private theorem callTaken_of_done' {W : Footprint} {sX t : State}
    (h : ExcTakenDone W sX t) : CallTaken W sX t :=
  Or.inl h

private theorem bigEndPre_of_execInvW' {W : Footprint} {sX u : State}
    (hI : ExecInvW W sX u) : LdstKit.BigEnd.bigEndPre u.regs := by
  have hu := hI.1.1.1.1.user
  exact ⟨hu.el0, hu.aarch64, hu.noAArch32Above, hu.aa64el0⟩

private theorem gcsPushAt_false_of_execInvW' {W : Footprint} {sX u : State}
    (hI : ExecInvW W sX u) : gcsPushAt u.regs = false := by
  have hGcs : featureAt u.regs .FEAT_GCS = false := hI.1.1.2.1.1.1.2.2.2.2.2.2.2.1
  simp only [gcsPushAt, gcsSelected, hGcs, Bool.false_and]

/-- Sub-dispatcher premise bundle for the `ModelIface.Step`/`Arch` call-kind lemmas whose `[F]`
interfaces are still being exported (D971/D972). -/
structure CallSubDispatchers : Prop where
  execInvW_same : ∀ {W : Footprint} {sX s t : State},
    t.regs = s.regs → t.mem = s.mem → t.tags = s.tags → ExecInvW W sX s → ExecInvW W sX t
  exc : ∀ {W : Footprint}, WriteFpOK W → ∀ {sX u : State},
    sX.regs.PSTATE.nRW = 0#1 → ExecInvW W sX u → ∀ (e : Exc), ExcCallPremise u e →
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) ((Call.exc e).run u)
  memRead : ∀ {W : Footprint}, WriteFpOK W → ∀ {sX u : State},
    sX.regs.PSTATE.nRW = 0#1 → ExecInvW W sX u →
    ∀ {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}, MemReadPremise u va n acc →
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (Mem_read va n acc u)
  memReadP : ∀ {W : Footprint}, WriteFpOK W → ∀ {sX u : State},
    sX.regs.PSTATE.nRW = 0#1 → ExecInvW W sX u →
    ∀ {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {pair : Bool},
    MemReadPPremise u va n acc pair →
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (Mem_read__1 va n acc pair u)
  memWriteP : ∀ {W : Footprint}, WriteFpOK W → ∀ {sX u : State},
    sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX → ExecInvW W sX u →
    ∀ {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {pair : Bool} {v : BitVec (n * 8)},
    MemWritePPremise u va n acc pair v →
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (Mem_set__1 va n acc pair v u)
  memWritePO : ∀ {W : Footprint}, WriteFpOK W → ∀ {sX u : State},
    sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX → ExecInvW W sX u →
    ∀ {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {pair hi : Bool} {v : BitVec (n * 8)},
    MemWritePOPremise u va n acc pair hi v →
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (Mem_set__2 va n acc pair hi v u)
  memAtomic : ∀ {W : Footprint}, WriteFpOK W → ∀ {sX u : State},
    sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX → ExecInvW W sX u →
    ∀ {k : Nat} {va : BitVec 64} {cmp op : BitVec k} {acc : AccessDescriptor},
    MemAtomicPremise u va cmp op acc →
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (MemAtomic va cmp op acc u)
  setExclusive : ∀ {W : Footprint}, WriteFpOK W → W.Pairwise Exception.Disj →
    ∀ {sX u : State}, sX.regs.PSTATE.nRW = 0#1 → ExecInvW W sX u →
    ∀ {va : BitVec 64} {size : Int}, MemSetExclusivePremise W u va size →
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) ((Call.mem (.setExclusive va size)).run u)
  exclusivePass : ∀ {W : Footprint}, WriteFpOK W → ∀ {sX u : State},
    sX.regs.PSTATE.nRW = 0#1 → ExecInvW W sX u →
    ∀ {va : BitVec 64} {size : Int}, MemExclusivePassPremise u va size →
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX)
      ((Call.mem (.exclusivePass va size)).run u)

/-- D971: proves `S3V2Top.Leaves.call_runOK2_of_gaps_writeV2` (ported from v10
`S3CallWriteV2.lean` + `S3PartTaken.lean:661`) given `CallSubDispatchers`. -/
theorem call_runOK2_of_gaps_writeV2 (hSub : CallSubDispatchers) :
    S3V2F.call_runOK2_of_gaps_writeV2 := by
  intro Q W hW hWd sX u ha64 hB calls α c hk hI hQ hNT excArgs el3Traps memReadArgs memStoreArgs
    memAtomicArgs memExclusiveArgs memGcsGuard memOpenKinds timedWaitCalls sysCalls
    userSysOtherCalls debugCalls failDsbTransaction otherCalls
  cases c with
  | barrier b =>
    refine runOK2_weaken_taken (fun _ => callTaken_of_done') ?_
    simp only [Call.run, PreSail.sail_barrier, PreSail.logEvent, modify, modifyGet,
      MonadStateOf.modifyGet, EStateM.modifyGet, RunOK2]
    exact hSub.execInvW_same (s := u) rfl rfl rfl hI
  | barrierExt b =>
    refine runOK2_weaken_taken (fun _ => callTaken_of_done') ?_
    simp only [Call.run, PreSail.sail_barrier_ext, PreSail.logEvent, modify, modifyGet,
      MonadStateOf.modifyGet, EStateM.modifyGet, RunOK2]
    exact hSub.execInvW_same (s := u) rfl rfl rfl hI
  | exc e =>
    exact (excArgs e hQ).elim
      (fun h => runOK2_weaken_taken (fun _ => callTaken_of_done') (hSub.exc hW ha64 hI e h))
      (fun h => runOK2_weaken_taken (fun _ => callTaken_of_done') (el3Traps e h))
  | mem mc =>
    cases mc with
    | read va n acc =>
      exact runOK2_weaken_taken (fun _ => callTaken_of_done')
        (hSub.memRead hW ha64 hI (memReadArgs.1 va n acc hQ))
    | readP va n acc pair =>
      exact runOK2_weaken_taken (fun _ => callTaken_of_done')
        (hSub.memReadP hW ha64 hI (memReadArgs.2 va n acc pair hQ))
    | write va n acc v =>
      exact runOK2_weaken_taken (fun _ => callTaken_of_done') (memStoreArgs.1 va n acc v hQ)
    | writeP va n acc pair v =>
      exact runOK2_weaken_taken (fun _ => callTaken_of_done')
        (hSub.memWriteP hW ha64 hB hI (memStoreArgs.2.1 va n acc pair v hQ))
    | writePO va n acc pair hi v =>
      exact runOK2_weaken_taken (fun _ => callTaken_of_done')
        (hSub.memWritePO hW ha64 hB hI (memStoreArgs.2.2 va n acc pair hi v hQ))
    | atomic va cmp op acc =>
      exact runOK2_weaken_taken (fun _ => callTaken_of_done')
        (hSub.memAtomic hW ha64 hB hI (memAtomicArgs va cmp op acc hQ))
    | setExclusive va size =>
      exact runOK2_weaken_taken (fun _ => callTaken_of_done')
        (hSub.setExclusive hW hWd ha64 hI ((memExclusiveArgs va size).1 hk hQ))
    | exclusivePass va size =>
      exact runOK2_weaken_taken (fun _ => callTaken_of_done')
        (hSub.exclusivePass hW ha64 hI ((memExclusiveArgs va size).2 hQ))
    | gcsPush v =>
      have hTrue := memGcsGuard.1 v hQ
      have hFalse := gcsPushAt_false_of_execInvW' hI
      exact absurd (hFalse.symm.trans hTrue) (by decide)
    | gcsPop v kind =>
      have hTrue := memGcsGuard.2 v kind hQ
      have hFalse := gcsPushAt_false_of_execInvW' hI
      exact absurd (hFalse.symm.trans hTrue) (by decide)
    | atomicRCW va cmp op acc => exact memOpenKinds.1 va cmp op acc hQ
    | tagRead va acc => exact memOpenKinds.2.1 va acc hQ
    | tagWrite va acc tag => exact memOpenKinds.2.2.1 va acc tag hQ
    | load64B va acc => exact memOpenKinds.2.2.2.1 va acc hk hQ
    | store64B va v acc => exact memOpenKinds.2.2.2.2.1 va v acc hk hQ
    | store64BRet va v acc => exact memOpenKinds.2.2.2.2.2 va v acc hk hQ
  | userSys op =>
    cases op with
    | timedWait tw => exact timedWaitCalls tw hk hQ
    | read _ _ => exact absurd trivial hNT
    | write _ _ => exact absurd trivial hNT
    | keyed _ _ => exact absurd trivial hNT
    | dcZva t => exact userSysOtherCalls (.dcZva t) (fun _ h => by cases h) hNT hQ
    | msrImm _ _ _ _ _ => exact absurd trivial hNT
    | hint _ => exact absurd trivial hNT
  | sys op => exact sysCalls op hNT hQ
  | debug op => exact debugCalls op hQ
  | failDsbTransaction => exact failDsbTransaction hQ
  | profile op => exact otherCalls.1 op hk hQ
  | pac op => exact otherCalls.2.1 op hk hQ
  | query q =>
    refine runOK2_weaken_taken (fun _ => callTaken_of_done') ?_
    obtain ⟨_, t, hrun, hr, hm, ht, _⟩ :=
      q.declared.1 u (otherCalls.2.2.1 q hQ (bigEndPre_of_execInvW' hI))
    simpa only [Call.run, hrun, RunOK2] using hSub.execInvW_same hr hm ht hI
  | defect d => exact otherCalls.2.2.2 d hQ

end IsaWitness.Std.Cycle.Proof.S3V2CallDispatch
