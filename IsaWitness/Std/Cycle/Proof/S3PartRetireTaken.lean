/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3PartTaken
public import IsaWitness.Std.Cycle.Proof.S3PartMidRetire
import all IsaWitness.Std.Cycle.Outcome
import all IsaWitness.Std.Arch.Exception.Internal.Entry
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3PartTaken

/-!
# S3 (f): `PartRetire` from the `PartTaken` gap list

`execForm_runOK_of_gaps` is the run outcome that `s3_partTaken_of_gaps` builds for every executing form (direct
and SEE-retry branch of `ExecForm`), stated on its own: from the `PartTaken` gaps, the case program run from
`sExec` ends in the weak execution invariant `ExecW sX` on a normal end and on untaken errors, and an EL1-or-above
taken exception is `ExcTakenDone`.

`s3_partRetire_of_takenGaps` closes `PartRetire` from the same gaps and the early-end gap R3: on a normal end,
`ExecW sX sR` gives `CycleExecReady sR`, `__ThisInstrEnc = A64` (`ExecFrame`) and `ShouldAdvanceIT = false`, which
is what `retire_of_ready` needs. The per-form run outcome (R2), `PartReadyExec` (R1) and the SEE-retry normal end
(R4) of `s3_partRetire_of_gaps` are not needed.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- **Run outcome of the executing form from the `PartTaken` gaps.** Every executing form (`ExecForm`, either
branch) run from `sExec` ends in `ExecW sX` on a normal end and on untaken errors; a taken exception that leaves EL0
is `ExcTakenDone` on the form's write footprint. -/
theorem execForm_runOK_of_gaps {Q : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop}
    -- **Gap 1a (Census — `ct-1` `S3Census` & open census forms)**: per-form `Writes ⊆ s3DataLocs`,
    -- `WriteFpOK`/`Pairwise Disj` on `writes.insert SEE`, `ViewQuiet entryReadLocs`, `Raises`,
    -- and `CallArgs Q`.
    (census : ∀ (inv : InventoryWitnesses) (s : IsaWitness.Std.State) (c : Translate.Cfg)
      (acc : AccessDescriptor), S3Hyp inv s c acc → PartTakenInventoryCensus Q inv)
    -- **Gap 1b (draw safety, per program: `Prog.DrawsSafe`, the corrected `prog_runOK_execInv` premise)**.
    (drawsSafe : ∀ (inv : InventoryWitnesses) (f : Form) (w : FormWitness f), inv f = some w →
      ∀ (real : Type) [SailReal real] [SailReal.Laws real] (cs : Case w.spec.Fields), cs ∈ w.spec.cases →
        ∀ fields, (cs.prog real fields).DrawsSafe)
    -- **Gap 1c (SEE-retry `ExecInvW` preservation)**: a shadowing form that raises `Error_See` from `sX`
    -- to `sExec` preserves `ExecInv` and modifies only `Register.SEE` (proved for all 3 shadowing families
    -- in `S3SeeRetry`).
    (seeRetryInv : ∀ {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
      {w : BitVec 32} {sX sExec : IsaWitness.Std.State} {d0 : DecodedForm inv}
      {c0 : Case d0.witness.spec.Fields} {e : exception},
      classify inv w = some d0 → c0 ∈ d0.witness.spec.cases → c0.ctx.Holds sX.regs →
      (c0.prog real d0.fields).run sX = .error (.User e) sExec → IsSEE e = true →
      ExecInv sX sX → ExecInvW [.bInt .SEE] sX sExec)
    -- **Gap 3 (`Exc` call arguments — Q-side `ExcArgsOK` + EL3 disjuncts; all 10 `Exc` constructors wired)**.
    (excArgs : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (e : Exc),
      ExecInvW W sX u → Q u (.exc e) → ExcCallPremise u e ∨ EL3TrapCallR u e)
    -- **Gap 3b (EL3 synchronous trap calls — `EL3TrapCallR` = `S3El3Traps.EL3TrapCall` ∨ `EL3RouteTrap` (userSys FP,
    -- WFx); provable under signed `el = 3#2`; also handed to the `userSys` / `sys` terminal gaps as `EL3TrapsAt`)**.
    (el3Traps : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (e : Exc),
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → ExecInvW W sX u →
      EL3TrapCallR u e → RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) ((Call.exc e).run u))
    -- **Gap 4 (`Mem.Call.read`/`readP` call arguments)**.
    (memReadArgs : ∀ {W : Footprint} {sX u : IsaWitness.Std.State},
      DataMemoryBacked sX → ExecInvW W sX u →
      (∀ va n acc, Q u (.mem (.read va n acc)) → MemReadPremise u va n acc) ∧
      (∀ va n acc pair, Q u (.mem (.readP va n acc pair)) → MemReadPPremise u va n acc pair))
    -- **Gap 5 (`Mem.Call.write`/`writeP`/`writePO` call arguments & `StorePost` tags)**.
    (memStoreArgs : ∀ {W : Footprint} {sX u : IsaWitness.Std.State},
      WriteFpOK W → sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX → ExecInvW W sX u →
      (∀ va n acc v, Q u (.mem (.write va n acc v)) → MemWritePremise u va n acc v) ∧
      (∀ va n acc pair v, Q u (.mem (.writeP va n acc pair v)) → MemWritePPremise u va n acc pair v) ∧
      (∀ va n acc pair hi v, Q u (.mem (.writePO va n acc pair hi v)) → MemWritePOPremise u va n acc pair hi v))
    -- **Gap 6 (`Mem.Call.atomic` call arguments & tags)**.
    (memAtomicArgs : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} {k : Nat}
      (va : BitVec 64) (cmp op : BitVec k) (acc : AccessDescriptor),
      DataMemoryBacked sX → ExecInvW W sX u → Q u (.mem (.atomic va cmp op acc)) →
        MemAtomicPremise u va cmp op acc)
    -- **Gap 7 (`Mem.Call.setExclusive`/`exclusivePass` call arguments & `__ExclusiveMonitorSet ∈ W`)**.
    (memExclusiveArgs : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (va : BitVec 64) (size : Int),
      ExecInvW W sX u →
      (Q u (.mem (.setExclusive va size)) → MemSetExclusivePremise W u va size) ∧
      (Q u (.mem (.exclusivePass va size)) → MemExclusivePassPremise u va size))
    -- **Gap 8 (`Mem.Call.gcsPush`/`gcsPop` guard: `gcsPushAt u.regs = true`, contradicted by `S3GcsUnreachable`)**.
    (memGcsGuard : ∀ {W : Footprint} {sX u : IsaWitness.Std.State},
      ExecInvW W sX u →
      (∀ v, Q u (.mem (.gcsPush v)) → gcsPushAt u.regs = true) ∧
      (∀ v kind, Q u (.mem (.gcsPop v kind)) → gcsPushAt u.regs = true))
    -- **Gap 9 (Open `Mem.Call` kinds — RCW/MTE tags vacuous via Q; LS64 unreachable via `ls64Out` + census field 7)**.
    (memOpenKinds : ∀ {W : Footprint} {sX u : IsaWitness.Std.State},
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX →
      ExecInvW W sX u →
      (∀ {k : Nat} (va : BitVec 64) (cmp op : BitVec k) (acc : AccessDescriptor),
        Q u (.mem (.atomicRCW va cmp op acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.atomicRCW va cmp op acc)).run u)) ∧
      (∀ va acc, Q u (.mem (.tagRead va acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.tagRead va acc)).run u)) ∧
      (∀ va acc tag, Q u (.mem (.tagWrite va acc tag)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.tagWrite va acc tag)).run u)) ∧
      (∀ va acc, featureAt u.regs .FEAT_LS64 = false → Q u (.mem (.load64B va acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.load64B va acc)).run u)) ∧
      (∀ va v acc, featureAt u.regs .FEAT_LS64 = false → Q u (.mem (.store64B va v acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.store64B va v acc)).run u)) ∧
      (∀ va v acc, featureAt u.regs .FEAT_LS64 = false → Q u (.mem (.store64BRet va v acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.store64BRet va v acc)).run u)))
    -- **Gap 10 (`UserSysOp.timedWait` — EL3 `SCR_EL3.TWE`/`TWI = 0#1`, `waitStateLocs ⊆ W`, and EL0 `EndOfInstruction ()`)**.
    (timedWaitArgs : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (tw : TimedWait),
      ExecInvW W sX u → Q u (.userSys (.timedWait tw)) → TimedWaitPremise W sX u tw)
    -- **Gap 11 (non-terminal `Call.sys`: `accessCheck`, `instr`, `instrR`, `instr128`, `read128`, `write128`; strong
    -- shape)**.
    (sysCalls : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : SysOp), ¬ PartTakenTerm (Call.sys op) →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → ExecInvW W sX u →
      Q u (.sys op) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.sys op).run u))
    -- **Gap 11T (`Call.sys (.writePState ..)`, the form's last call — terminal shape via `prog_runOK_execInvTS`;
    -- burn-5 `SysGen.sys_writePState_runOK2`)**: a PSTATE write changes entry reads, so only `ExecW sX` holds after it.
    (sysCallsT : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (field : PSTATEField) (operand : BitVec 4),
      ExecInvW W sX u → Q u (.sys (.writePState field operand)) →
      RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys (.writePState field operand)).run u))
    -- **Gap 11R (generic `Call.sys (.read ..)` / `(.write ..)` as the form's last call — terminal shape; pipeline's
    -- per-register `Pt` lemmas)**.
    (sysRegCallsT : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : SysOp), PartTakenTerm (Call.sys op) →
      (∀ f o, op ≠ .writePState f o) →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX →
      UserView.CycleInterruptEntryConfig u.regs → EL3TrapsAt W sX → ExecInvW W sX u → Q u (.sys op) →
      RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys op).run u))
    -- **Gap 10b (plain `WFE` / `WFI` hint wait premise, `HintWaitPremise`)**.
    (hintWaitArgs : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : SystemHintOp),
      ExecInvW W sX u → Q u (.userSys (.hint op)) → HintWaitPremise W op)
    -- **Gap 12 (Non-`timedWait`, non-terminal `Call.userSys`: `dcZva`; strong shape)**.
    (userSysOtherCalls : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : UserSysOp),
      (∀ tw, op ≠ .timedWait tw) → ¬ PartTakenTerm (Call.userSys op) →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX →
      UserView.CycleInterruptEntryConfig u.regs →
      ExecInvW W sX u → Q u (.userSys op) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.userSys op).run u))
    -- **Gap 12T (terminal `Call.userSys`: `read`, `write`, `msrImm`, `keyed`, `hint` as the form's last call;
    -- `S3UserSysReg` / `S3UserSysHint`'s `Pt` shape, boss bdbf). The interrupt-entry configuration (`S3Hyp.intCfg`,
    -- features constant) is threaded in for ESB (boss c64d); a plain WFE / WFI gets its `HintWaitPremise` (boss fdef)**.
    (userSysCallsT : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : UserSysOp),
      PartTakenTerm (Call.userSys op) →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX →
      UserView.CycleInterruptEntryConfig u.regs → (∀ h, op = .hint h → HintWaitPremise W h) →
      EL3TrapsAt W sX → ExecInvW W sX u → Q u (.userSys op) →
      RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.userSys op).run u))
    -- **Gap 13 (`Call.debug` — rows 9–10)**.
    (debugCalls : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : DebugOp),
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → ExecInvW W sX u →
      Q u (.debug op) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.debug op).run u))
    -- **Gap 14 (`Call.failDsbTransaction` — rows 11–12, unreachable under `FEAT_TME = false`)**.
    (failDsbTransaction : ∀ {W : Footprint} {sX u : IsaWitness.Std.State},
      ExecInvW W sX u → Q u .failDsbTransaction →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) (Call.failDsbTransaction.run u))
    -- **Gap 15 (Remaining non-exc call classes: `profile`, `pac`, `query`, `defect`)**.
    (otherCalls : ∀ {W : Footprint} {sX u : IsaWitness.Std.State},
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → ExecInvW W sX u →
      (∀ op, Q u (.profile op) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.profile op).run u)) ∧
      (∀ op, Q u (.pac op) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.pac op).run u)) ∧
      (∀ {α : Type} (q : RegQuery α), Q u (.query q) → LdstKit.BigEnd.bigEndPre u.regs → q.pre u.regs) ∧
      (∀ d, Q u (.defect d) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.defect d).run u))) :
    ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses) (s : IsaWitness.Std.State)
      (c : Translate.Cfg) (acc : AccessDescriptor), S3Hyp inv s c acc →
    ∀ sF sX sExec drawn w (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s sF sX drawn w → ExecForm real inv w sX sExec d cs →
      RunOK (ExecW sX) (fun t => t.regs.PSTATE.EL ≠ 0#2 → ExcTakenDone (execWritesFp (d.witness.effects.writes ++ callWrites d.witness.effects.calls)) sX t)
        ((cs.prog real d.fields).run sExec) := by
  intro real _ _ inv s c acc H sF sX sExec drawn w d cs hReach hExecF
  obtain ⟨hcs, _, hExecArm⟩ := hExecF
  have hInv : inv d.form = some d.witness := d.inInv
  obtain ⟨hWritesSub, hWriteFpOK, hWriteDisj, hViewQuiet, hRaisesAllowed, hCallArgs, hLs64Calls⟩ :=
    census inv s c acc H d.form d.witness hInv
  obtain ⟨hExec, hBacked, ha64, hFIX⟩ := reachExec_execInv H hReach
  have hFeatS : ∀ f, featureAt sX.regs f = featureAt s.regs f := fun f => by simp only [featureAt, hFIX]
  have hIntU : ∀ {W : Footprint} {u : IsaWitness.Std.State}, ExecInvW W sX u →
      UserView.CycleInterruptEntryConfig u.regs := fun hI =>
    ⟨hI.1.1.2.1.1.1, ((execInvW_featureAt_eq hI _).trans (hFeatS _)).trans H.intCfg.2.1, hI.1.1.2.1.1.2.1,
      ((execInvW_featureAt_eq hI _).trans (hFeatS _)).trans H.intCfg.2.2.2⟩
  have hEL3 : ∀ {W : Footprint}, WriteFpOK W → W.Pairwise Exception.Disj → EL3TrapsAt W sX :=
    fun hW hWd _ e hIt h => el3Traps e hW hWd ha64 hIt h
  have hLs64Off : d.form ∈ ls64Forms → featureAt sX.regs .FEAT_LS64 = false := by
    intro hMem
    cases hF : featureAt sX.regs .FEAT_LS64 with
    | false => rfl
    | true =>
      have hFs : featureAt s.regs .FEAT_LS64 = true := by
        simpa only [featureAt, hFIX] using hF
      have hNone := H.ls64Out hFs d.form hMem
      rw [hInv] at hNone
      cases hNone
  let W' : Footprint := execWritesFp (d.witness.effects.writes ++ callWrites d.witness.effects.calls)
  have hStart : ExecInvW W' sX sExec := by
    rcases hExecArm with ⟨_, hEq⟩ | ⟨d0, c0, e0, hcl0, hc0, hctx0, hrun0, hsee0, _, _⟩
    · rw [hEq]; exact ⟨hExec, Exception.restore_self W' sX.regs⟩
    · have hSeeInv : ExecInvW [.bInt .SEE] sX sExec :=
        seeRetryInv hcl0 hc0 hctx0 hrun0 hsee0 hExec
      refine ⟨hSeeInv.1, ?_⟩
      have hPerm : W'.Perm (.bInt .SEE :: W'.erase (.bInt .SEE)) :=
        List.perm_cons_erase (see_mem_execWritesFp _)
      rw [Exception.restore_perm hPerm hWriteDisj]
      change Footprint.restore ([Loc.bInt .SEE] ++ W'.erase (.bInt .SEE)) sX.regs sExec.regs = sX.regs
      rw [Exception.restore_append, hSeeInv.2, Exception.restore_self]
  have hRunOK : RunOK (ExecW sX) (fun t => t.regs.PSTATE.EL ≠ 0#2 → ExcTakenDone W' sX t)
      ((cs.prog real d.fields).run sExec) :=
    prog_runOK_execInvTS (Term := PartTakenTerm) sX W' hWriteDisj
      (fun _ hl => mem_execWritesFp_of_mem (List.mem_append_left _ hl))
      (fun l hl => hWritesSub l (List.mem_append_left _ hl))
      (fun c u hk hI hQ hNT =>
        runOK2_weaken_taken (E2 := fun t => t.regs.PSTATE.EL ≠ 0#2 → ExcTakenDone W' sX t)
          (fun _ h hne => h.elim id fun h0 => absurd h0.2 hne) <|
        call_runOK2_of_gaps hWriteFpOK hWriteDisj ha64 hBacked c hk hI hQ hNT
          (fun e h => excArgs e hI h)
          (fun e h => el3Traps e hWriteFpOK hWriteDisj ha64 hI h)
          (memReadArgs hBacked hI)
          (memStoreArgs hWriteFpOK ha64 hBacked hI)
          (fun va cmp op acc h => memAtomicArgs va cmp op acc hBacked hI h)
          (fun va sz => ⟨fun _ => (memExclusiveArgs va sz hI).1, (memExclusiveArgs va sz hI).2⟩)
          (memGcsGuard hI)
          (let hOpen := memOpenKinds hWriteFpOK hWriteDisj ha64 hBacked hI
           ⟨hOpen.1, hOpen.2.1, hOpen.2.2.1,
            fun va acc hkc => hOpen.2.2.2.1 va acc
              ((execInvW_featureAt_eq hI .FEAT_LS64).trans
                (hLs64Off (hLs64Calls .load64B (by simp) hkc))),
            fun va v acc hkc => hOpen.2.2.2.2.1 va v acc
              ((execInvW_featureAt_eq hI .FEAT_LS64).trans
                (hLs64Off (hLs64Calls .store64B (by simp) hkc))),
            fun va v acc hkc => hOpen.2.2.2.2.2 va v acc
              ((execInvW_featureAt_eq hI .FEAT_LS64).trans
                (hLs64Off (hLs64Calls .store64BRet (by simp) hkc)))⟩)
          (fun tw _ h => timedWait_runOK2_of_premise hWriteFpOK hWriteDisj ha64 hI tw (timedWaitArgs tw hI h))
          (fun op hne h => sysCalls op hne hWriteFpOK hWriteDisj ha64 hI h)
          (fun op hne hnt h => userSysOtherCalls op hne hnt hWriteFpOK hWriteDisj ha64 hBacked (hIntU hI) hI h)
          (fun op h => debugCalls op hWriteFpOK hWriteDisj ha64 hI h)
          (failDsbTransaction hI)
          (let hO := otherCalls hWriteFpOK hWriteDisj ha64 hI
           ⟨fun op _ hq => hO.1 op hq, fun op _ hq => hO.2.1 op hq, hO.2.2⟩))
      (fun c u _ hI hQ hT =>
        runOK2_weaken_taken (E2 := fun t => t.regs.PSTATE.EL ≠ 0#2 → ExcTakenDone W' sX t)
          (fun _ h hne => h.elim id fun h0 => absurd h0.2 hne) <|
        callT_runOK2_of_gaps c hQ hT (fun f o h => sysCallsT f o hI h)
          (fun op ht hne h => sysRegCallsT op ht hne hWriteFpOK hWriteDisj ha64 hBacked (hIntU hI) (hEL3 hWriteFpOK hWriteDisj) hI h)
          (fun op ht h => userSysCallsT op ht hWriteFpOK hWriteDisj ha64 hBacked (hIntU hI)
            (fun h' hop => by subst hop; exact hintWaitArgs h' hI h) (hEL3 hWriteFpOK hWriteDisj) hI h))
      (fun e u hrk hI => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrk
        rcases hrk with hU | hS | hT | hP
        · exact raiseOK2_untaken (fun _ h => h.1.1) e u (by simp [hU]) hI
        · exact raiseOK2_untaken (fun _ h => h.1.1) e u (by simp [hS]) hI
        · have he : e = .Error_ExceptionTaken () := by cases e <;> simp [RaiseKind.of] at hT; rfl
          subst he
          unfold RunOK2
          refine ⟨by simp [AllowedExc, IsExceptionTaken], ?_⟩
          simp only [IsExceptionTaken, ↓reduceIte]
          exact fun hne => absurd ((cycleExecReady_iff u).1 hI.1.1.1).1.user.el0 hne
        · exact raiseOK2_untaken (fun _ h => h.1.1) e u (by simp [hP]) hI)
      (cs.prog real d.fields)
      (hViewQuiet real cs hcs d.fields)
      (d.witness.effects.writes_ok cs hcs real d.fields)
      (d.witness.effects.calls_ok cs hcs real d.fields)
      (hRaisesAllowed real cs hcs d.fields)
      (drawsSafe inv d.form d.witness hInv real cs hcs d.fields)
      (hCallArgs real cs hcs d.fields)
      sExec hStart
  exact hRunOK

/-- **(f) `PartRetire` from the `PartTaken` gaps and the early-end gap.** Normal end: `execForm_runOK_of_gaps` gives
`ExecW sX sR`, hence `CycleExecReady sR`, `__ThisInstrEnc = A64` and `ShouldAdvanceIT = false`, and `retire_of_ready`
finishes. Early end: as in `s3_partRetire_of_gaps`. -/
theorem s3_partRetire_of_takenGaps {Q : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop}
    -- **Gap 1a (Census — `ct-1` `S3Census` & open census forms)**: per-form `Writes ⊆ s3DataLocs`,
    -- `WriteFpOK`/`Pairwise Disj` on `writes.insert SEE`, `ViewQuiet entryReadLocs`, `Raises`,
    -- and `CallArgs Q`.
    (census : ∀ (inv : InventoryWitnesses) (s : IsaWitness.Std.State) (c : Translate.Cfg)
      (acc : AccessDescriptor), S3Hyp inv s c acc → PartTakenInventoryCensus Q inv)
    -- **Gap 1b (draw safety, per program: `Prog.DrawsSafe`, the corrected `prog_runOK_execInv` premise)**.
    (drawsSafe : ∀ (inv : InventoryWitnesses) (f : Form) (w : FormWitness f), inv f = some w →
      ∀ (real : Type) [SailReal real] [SailReal.Laws real] (cs : Case w.spec.Fields), cs ∈ w.spec.cases →
        ∀ fields, (cs.prog real fields).DrawsSafe)
    -- **Gap 1c (SEE-retry `ExecInvW` preservation)**: a shadowing form that raises `Error_See` from `sX`
    -- to `sExec` preserves `ExecInv` and modifies only `Register.SEE` (proved for all 3 shadowing families
    -- in `S3SeeRetry`).
    (seeRetryInv : ∀ {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
      {w : BitVec 32} {sX sExec : IsaWitness.Std.State} {d0 : DecodedForm inv}
      {c0 : Case d0.witness.spec.Fields} {e : exception},
      classify inv w = some d0 → c0 ∈ d0.witness.spec.cases → c0.ctx.Holds sX.regs →
      (c0.prog real d0.fields).run sX = .error (.User e) sExec → IsSEE e = true →
      ExecInv sX sX → ExecInvW [.bInt .SEE] sX sExec)
    -- **Gap 3 (`Exc` call arguments — Q-side `ExcArgsOK` + EL3 disjuncts; all 10 `Exc` constructors wired)**.
    (excArgs : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (e : Exc),
      ExecInvW W sX u → Q u (.exc e) → ExcCallPremise u e ∨ EL3TrapCallR u e)
    -- **Gap 3b (EL3 synchronous trap calls — `EL3TrapCallR` = `S3El3Traps.EL3TrapCall` ∨ `EL3RouteTrap` (userSys FP,
    -- WFx); provable under signed `el = 3#2`; also handed to the `userSys` / `sys` terminal gaps as `EL3TrapsAt`)**.
    (el3Traps : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (e : Exc),
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → ExecInvW W sX u →
      EL3TrapCallR u e → RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) ((Call.exc e).run u))
    -- **Gap 4 (`Mem.Call.read`/`readP` call arguments)**.
    (memReadArgs : ∀ {W : Footprint} {sX u : IsaWitness.Std.State},
      DataMemoryBacked sX → ExecInvW W sX u →
      (∀ va n acc, Q u (.mem (.read va n acc)) → MemReadPremise u va n acc) ∧
      (∀ va n acc pair, Q u (.mem (.readP va n acc pair)) → MemReadPPremise u va n acc pair))
    -- **Gap 5 (`Mem.Call.write`/`writeP`/`writePO` call arguments & `StorePost` tags)**.
    (memStoreArgs : ∀ {W : Footprint} {sX u : IsaWitness.Std.State},
      WriteFpOK W → sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX → ExecInvW W sX u →
      (∀ va n acc v, Q u (.mem (.write va n acc v)) → MemWritePremise u va n acc v) ∧
      (∀ va n acc pair v, Q u (.mem (.writeP va n acc pair v)) → MemWritePPremise u va n acc pair v) ∧
      (∀ va n acc pair hi v, Q u (.mem (.writePO va n acc pair hi v)) → MemWritePOPremise u va n acc pair hi v))
    -- **Gap 6 (`Mem.Call.atomic` call arguments & tags)**.
    (memAtomicArgs : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} {k : Nat}
      (va : BitVec 64) (cmp op : BitVec k) (acc : AccessDescriptor),
      DataMemoryBacked sX → ExecInvW W sX u → Q u (.mem (.atomic va cmp op acc)) →
        MemAtomicPremise u va cmp op acc)
    -- **Gap 7 (`Mem.Call.setExclusive`/`exclusivePass` call arguments & `__ExclusiveMonitorSet ∈ W`)**.
    (memExclusiveArgs : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (va : BitVec 64) (size : Int),
      ExecInvW W sX u →
      (Q u (.mem (.setExclusive va size)) → MemSetExclusivePremise W u va size) ∧
      (Q u (.mem (.exclusivePass va size)) → MemExclusivePassPremise u va size))
    -- **Gap 8 (`Mem.Call.gcsPush`/`gcsPop` guard: `gcsPushAt u.regs = true`, contradicted by `S3GcsUnreachable`)**.
    (memGcsGuard : ∀ {W : Footprint} {sX u : IsaWitness.Std.State},
      ExecInvW W sX u →
      (∀ v, Q u (.mem (.gcsPush v)) → gcsPushAt u.regs = true) ∧
      (∀ v kind, Q u (.mem (.gcsPop v kind)) → gcsPushAt u.regs = true))
    -- **Gap 9 (Open `Mem.Call` kinds — RCW/MTE tags vacuous via Q; LS64 unreachable via `ls64Out` + census field 7)**.
    (memOpenKinds : ∀ {W : Footprint} {sX u : IsaWitness.Std.State},
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX →
      ExecInvW W sX u →
      (∀ {k : Nat} (va : BitVec 64) (cmp op : BitVec k) (acc : AccessDescriptor),
        Q u (.mem (.atomicRCW va cmp op acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.atomicRCW va cmp op acc)).run u)) ∧
      (∀ va acc, Q u (.mem (.tagRead va acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.tagRead va acc)).run u)) ∧
      (∀ va acc tag, Q u (.mem (.tagWrite va acc tag)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.tagWrite va acc tag)).run u)) ∧
      (∀ va acc, featureAt u.regs .FEAT_LS64 = false → Q u (.mem (.load64B va acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.load64B va acc)).run u)) ∧
      (∀ va v acc, featureAt u.regs .FEAT_LS64 = false → Q u (.mem (.store64B va v acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.store64B va v acc)).run u)) ∧
      (∀ va v acc, featureAt u.regs .FEAT_LS64 = false → Q u (.mem (.store64BRet va v acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.store64BRet va v acc)).run u)))
    -- **Gap 10 (`UserSysOp.timedWait` — EL3 `SCR_EL3.TWE`/`TWI = 0#1`, `waitStateLocs ⊆ W`, and EL0 `EndOfInstruction ()`)**.
    (timedWaitArgs : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (tw : TimedWait),
      ExecInvW W sX u → Q u (.userSys (.timedWait tw)) → TimedWaitPremise W sX u tw)
    -- **Gap 11 (non-terminal `Call.sys`: `accessCheck`, `instr`, `instrR`, `instr128`, `read128`, `write128`; strong
    -- shape)**.
    (sysCalls : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : SysOp), ¬ PartTakenTerm (Call.sys op) →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → ExecInvW W sX u →
      Q u (.sys op) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.sys op).run u))
    -- **Gap 11T (`Call.sys (.writePState ..)`, the form's last call — terminal shape via `prog_runOK_execInvTS`;
    -- burn-5 `SysGen.sys_writePState_runOK2`)**: a PSTATE write changes entry reads, so only `ExecW sX` holds after it.
    (sysCallsT : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (field : PSTATEField) (operand : BitVec 4),
      ExecInvW W sX u → Q u (.sys (.writePState field operand)) →
      RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys (.writePState field operand)).run u))
    -- **Gap 11R (generic `Call.sys (.read ..)` / `(.write ..)` as the form's last call — terminal shape; pipeline's
    -- per-register `Pt` lemmas)**.
    (sysRegCallsT : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : SysOp), PartTakenTerm (Call.sys op) →
      (∀ f o, op ≠ .writePState f o) →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX →
      UserView.CycleInterruptEntryConfig u.regs → EL3TrapsAt W sX → ExecInvW W sX u → Q u (.sys op) →
      RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys op).run u))
    -- **Gap 10b (plain `WFE` / `WFI` hint wait premise, `HintWaitPremise`)**.
    (hintWaitArgs : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : SystemHintOp),
      ExecInvW W sX u → Q u (.userSys (.hint op)) → HintWaitPremise W op)
    -- **Gap 12 (Non-`timedWait`, non-terminal `Call.userSys`: `dcZva`; strong shape)**.
    (userSysOtherCalls : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : UserSysOp),
      (∀ tw, op ≠ .timedWait tw) → ¬ PartTakenTerm (Call.userSys op) →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX →
      UserView.CycleInterruptEntryConfig u.regs →
      ExecInvW W sX u → Q u (.userSys op) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.userSys op).run u))
    -- **Gap 12T (terminal `Call.userSys`: `read`, `write`, `msrImm`, `keyed`, `hint` as the form's last call;
    -- `S3UserSysReg` / `S3UserSysHint`'s `Pt` shape, boss bdbf). The interrupt-entry configuration (`S3Hyp.intCfg`,
    -- features constant) is threaded in for ESB (boss c64d); a plain WFE / WFI gets its `HintWaitPremise` (boss fdef)**.
    (userSysCallsT : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : UserSysOp),
      PartTakenTerm (Call.userSys op) →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX →
      UserView.CycleInterruptEntryConfig u.regs → (∀ h, op = .hint h → HintWaitPremise W h) →
      EL3TrapsAt W sX → ExecInvW W sX u → Q u (.userSys op) →
      RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.userSys op).run u))
    -- **Gap 13 (`Call.debug` — rows 9–10)**.
    (debugCalls : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : DebugOp),
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → ExecInvW W sX u →
      Q u (.debug op) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.debug op).run u))
    -- **Gap 14 (`Call.failDsbTransaction` — rows 11–12, unreachable under `FEAT_TME = false`)**.
    (failDsbTransaction : ∀ {W : Footprint} {sX u : IsaWitness.Std.State},
      ExecInvW W sX u → Q u .failDsbTransaction →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) (Call.failDsbTransaction.run u))
    -- **Gap 15 (Remaining non-exc call classes: `profile`, `pac`, `query`, `defect`)**.
    (otherCalls : ∀ {W : Footprint} {sX u : IsaWitness.Std.State},
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → ExecInvW W sX u →
      (∀ op, Q u (.profile op) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.profile op).run u)) ∧
      (∀ op, Q u (.pac op) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.pac op).run u)) ∧
      (∀ {α : Type} (q : RegQuery α), Q u (.query q) → LdstKit.BigEnd.bigEndPre u.regs → q.pre u.regs) ∧
      (∀ d, Q u (.defect d) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.defect d).run u)))
    -- **Gap R3 (census, early end)**: when a case program raises `ExceptionTaken` and stays at EL0
    -- (`EndOfInstruction ()`: skipped hints, `Constraint_NOP`), its end state satisfies the weak execution
    -- invariant `ExecW sExec sMid` (l6-2's `S3EarlyEnd` proves this for each of the 7 raise sites).
    (earlyEnd : ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses) (s : State)
      (c : Translate.Cfg) (acc : AccessDescriptor), S3Hyp inv s c acc →
      ∀ sF sX sExec drawn w (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s sF sX drawn w → ExecForm real inv w sX sExec d cs → LdxpOverlap128Word w = false →
      ∀ sMid, (cs.prog real d.fields).run sExec = .error (.User (.Error_ExceptionTaken ())) sMid →
        sMid.regs.PSTATE.EL = 0#2 → ExecW sExec sMid) :
    PartRetire := by
  unfold PartRetire
  refine ⟨?_, ?_⟩
  · intro real _ _ inv s c acc H sF sX sExec drawn w d cs hreach hform _ sR hrun
    have h := execForm_runOK_of_gaps (Q := Q) (census := census) (drawsSafe := drawsSafe) (seeRetryInv := seeRetryInv) (excArgs := excArgs) (el3Traps := el3Traps) (memReadArgs := memReadArgs) (memStoreArgs := memStoreArgs) (memAtomicArgs := memAtomicArgs) (memExclusiveArgs := memExclusiveArgs) (memGcsGuard := memGcsGuard) (memOpenKinds := memOpenKinds) (timedWaitArgs := timedWaitArgs) (sysCalls := sysCalls) (sysCallsT := sysCallsT) (sysRegCallsT := sysRegCallsT) (hintWaitArgs := hintWaitArgs) (userSysOtherCalls := userSysOtherCalls) (userSysCallsT := userSysCallsT) (debugCalls := debugCalls) (failDsbTransaction := failDsbTransaction) (otherCalls := otherCalls) real inv s c acc H sF sX sExec drawn w d cs hreach hform
    rw [hrun] at h
    obtain ⟨hER, hFr, _, hIT, _⟩ := execW_iff.1 h
    obtain ⟨hstep, hns⟩ := (cycleExecReady_iff sR).1 hER
    exact retire_of_ready sR hstep hns hstep.user.el0 hFr.2 hIT
  · intro real _ _ inv s c acc H sF sX sExec drawn w d cs hreach hform hl sMid hrun hel
    exact (earlyEndDone_iff sMid).1
      (earlyEndDone_of_execW (earlyEnd real inv s c acc H sF sX sExec drawn w d cs hreach hform hl sMid hrun hel)).2

end


end IsaWitness.Std.Cycle.Proof
