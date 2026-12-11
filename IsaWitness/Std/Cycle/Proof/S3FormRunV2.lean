/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Std.Cycle.Proof.S3WriteFpSee
public import IsaWitness.Std.Cycle.Proof.S3WaitPremises
import all IsaWitness.Std.Cycle.Proof.S3WaitPremises
public import IsaWitness.Std.Cycle.Proof.S3TakenOutcome
import all IsaWitness.Std.Cycle.Proof.S3TakenOutcome
public import IsaWitness.Std.Cycle.Proof.S3MemPremises
import all IsaWitness.Std.Cycle.Proof.S3MemPremises
public import IsaWitness.Std.Cycle.Proof.S3TakenCensus
import all IsaWitness.Std.Cycle.Proof.S3TakenCensus
public import IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
public import IsaWitness.Std.Cycle.Proof.S3TakenFp
import all IsaWitness.Std.Cycle.Proof.S3TakenFp
public import IsaWitness.Std.Cycle.Proof.S3Parts
public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Cycle.Proof.S3ReachExecInv
public import IsaWitness.Std.Cycle.Proof.S3MemStateFacts
public import IsaWitness.Std.Cycle.Proof.S3ProfileWeak
public import IsaWitness.Std.Model.EndOfDecode
public import IsaWitness.Std.Forms.System.HaltControl
public import IsaWitness.Std.Forms.System.DsbBody
public import IsaWitness.Std.Cycle.Proof.S3El3Traps
public import IsaWitness.Std.Arch.SysTableFpModel
public import IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
public import IsaWitness.Std.Cycle.Proof.S3SpAlign
public import IsaWitness.Std.Cycle.Proof.S3AlignAbort
public import IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
public import IsaWitness.Std.Cycle.Proof.S3ReadCross
public import IsaWitness.Std.Cycle.Proof.S3StoreCall
public import IsaWitness.Std.Cycle.Proof.S3StoreCross
public import IsaWitness.Std.Cycle.Proof.S3StoreSimd
public import IsaWitness.Std.Cycle.Proof.S3StoreOrdered
public import IsaWitness.Std.Cycle.Proof.S3StoreOrderedCross
public import IsaWitness.Std.Cycle.Proof.S3StoreByteCross
public import IsaWitness.Std.Cycle.Proof.S3StoreByteCrossValue
public import IsaWitness.Std.Cycle.Proof.S3StoreOrderedData
public import IsaWitness.Std.Cycle.Proof.S3ReadCrossValue
public import IsaWitness.Std.Cycle.Proof.S3ReadOrderedDataValue
public import IsaWitness.Std.Cycle.Proof.S3StxrCall
public import IsaWitness.Std.Cycle.Proof.S3AtomicCall
public import IsaWitness.Std.Cycle.Proof.S3ExclusiveCall
public import IsaWitness.Std.Cycle.Proof.S3TimedWaitCall
public import IsaWitness.Std.Cycle.Proof.S3GcsUnreachable
public import IsaWitness.Std.Cycle.Proof.S3TerminalCallStrict
public import IsaWitness.Std.Cycle.Proof.S3ReadOrderedMis
public import IsaWitness.Std.Cycle.Proof.S3ReadExclusive
public import IsaWitness.Std.Cycle.Proof.S3ReadSimd
public import IsaWitness.Std.Cycle.Proof.S3ReadTagFree
public import IsaWitness.Std.Cycle.Proof.S3ReadyExec
import all IsaWitness.Std.Cycle.Outcome
import all IsaWitness.Std.Arch.Exception.Internal.Entry
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsTransport
import all IsaWitness.Std.Cycle.Proof.EntrySyncEnd
import all IsaWitness.Std.Arch.Exception.Internal.UndefEntry
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat
import all IsaWitness.Std.Cycle.Proof.S3TimedWaitCall
import all IsaWitness.Std.Cycle.Proof.S3TimedWaitCall.Core
import all IsaWitness.Std.Cycle.Proof.S3ReadTagFreeStmt
public import IsaWitness.Std.Cycle.Proof.S3ReadPairCross
public import IsaWitness.Std.Cycle.Proof.S3GapReadSimdMid
public import IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
public import IsaWitness.Std.Cycle.Kit.RunOutcome.Defs.FormRunV2

/-!
# S3 (c) and retire R2: `FormRunOutcomeV2` from the `PartTaken` machinery (decision 224)

`formRunV2_of_gaps` runs the program induction of `s3_partTaken_of_gaps` (`prog_runOK_execInvTS` with the same
per-call obligations) from the execute-ready state `sX` itself, with the taken-branch obligation weakened to `True`,
and projects: a normal end is in `ExecW sX`, so execution-ready with `X` (given `ExecW sX ⇒ X`); a `User` error has
an allowed kind. Its hypotheses are `s3_partTaken_of_gaps`'s, without the SEE-retry gap.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

theorem formRunV2_of_gaps {Q : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop}
    -- **Gap 1a (Census — `ct-1` `S3Census` & open census forms)**: per-form `Writes ⊆ s3DataLocs`,
    -- `WriteFpOK`/`Pairwise Disj` on `writes.insert SEE`, `ViewQuiet entryReadLocs`, `Raises`,
    -- and `CallArgs Q`.
    (census : ∀ (inv : InventoryWitnesses) (s : IsaWitness.Std.State) (c : Translate.Cfg)
      (acc : AccessDescriptor), S3Hyp inv s c acc → PartTakenInventoryCensus Q inv)
    -- **Gap 1b (draw safety, per program: `Prog.DrawsSafe`, the corrected `prog_runOK_execInv` premise)**.
    (drawsSafe : ∀ (inv : InventoryWitnesses) (f : Form) (w : FormWitness f), inv f = some w →
      ∀ (real : Type) [SailReal real] [SailReal.Laws real] (cs : Case w.spec.Fields), cs ∈ w.spec.cases →
        ∀ fields, (cs.prog real fields).DrawsSafe)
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
      DataMemoryBacked sX → ExecInvW W sX u →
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
      W.Pairwise Exception.Disj → DataMemoryBacked sX → Mem.Store.MemPremises sX → ExecInvW W sX u →
      (Loc.bBool .__ExclusiveMonitorSet ∈ W → Q u (.mem (.setExclusive va size)) →
        MemSetExclusivePremise W u va size) ∧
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
      (∀ va v acc, featureAt u.regs .FEAT_LS64_V = false ∧ featureAt u.regs .FEAT_LS64_ACCDATA = false →
        Q u (.mem (.store64BRet va v acc)) →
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
    (X : IsaWitness.Std.State → Prop) (hX : ∀ sX t, ExecW sX t → X t) :
    ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses) (d : DecodedForm inv),
      FormRunOutcomeV2 real inv X d := by
  intro real _ _ inv d s c acc H sF sX drawn w hReach _ _ cs hcs _ _ hMemX _ _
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
  have hStart : ExecInvW W' sX sX := ⟨hExec, Exception.restore_self W' sX.regs⟩
  have hRunOK : RunOK (ExecW sX) (fun _ => True) ((cs.prog real d.fields).run sX) :=
    prog_runOK_execInvTS (Term := PartTakenTerm) sX W' hWriteDisj
      (fun _ hl => mem_execWritesFp_of_mem (List.mem_append_left _ hl))
      (fun l hl => hWritesSub l (List.mem_append_left _ hl))
      (fun c u hk hI hQ hNT =>
        runOK2_weaken_taken (E2 := fun _ => True) (fun _ _ => trivial) <|
        call_runOK2_of_gaps hWriteFpOK hWriteDisj ha64 hBacked c hk hI hQ hNT
          (fun e h => excArgs e hI h)
          (fun e h => el3Traps e hWriteFpOK hWriteDisj ha64 hI h)
          (memReadArgs hBacked hI)
          (memStoreArgs hBacked hI)
          (fun va cmp op acc h => memAtomicArgs va cmp op acc hBacked hI h)
          (fun va sz => ⟨fun hk hq => (memExclusiveArgs va sz hWriteDisj hBacked hMemX hI).1
              (mem_execWritesFp_of_mem (List.mem_append_right _ (monitor_mem_callWrites hk))) hq,
            (memExclusiveArgs va sz hWriteDisj hBacked hMemX hI).2⟩)
          (memGcsGuard hI)
          (let hOpen := memOpenKinds hWriteFpOK hWriteDisj ha64 hBacked hI
           ⟨hOpen.1, hOpen.2.1, hOpen.2.2.1,
            fun va acc hkc => hOpen.2.2.2.1 va acc
              ((execInvW_featureAt_eq hI .FEAT_LS64).trans
                (hLs64Off (hLs64Calls .load64B (by simp) hkc))),
            fun va v acc hkc => hOpen.2.2.2.2.1 va v acc
              ((execInvW_featureAt_eq hI .FEAT_LS64).trans
                (hLs64Off (hLs64Calls .store64B (by simp) hkc))),
            fun va v acc hkc => hOpen.2.2.2.2.2 va v acc (by
              -- decision 15 (`ls64Dep`) at `s`, transported to `u`: LS64 off forces LS64_V/ACCDATA off.
              have hUS : ∀ f, featureAt _ f = featureAt s.regs f := fun f =>
                (execInvW_featureAt_eq hI f).trans (hFeatS f)
              have hs : featureAt s.regs .FEAT_LS64 = false :=
                (hFeatS _).symm.trans (hLs64Off (hLs64Calls .store64BRet (by simp) hkc))
              refine ⟨(hUS _).trans ?_, (hUS _).trans ?_⟩
              · cases h : featureAt s.regs .FEAT_LS64_V with
                | false => rfl
                | true => exact absurd (H.ls64Dep (Or.inl h)) (by rw [hs]; decide)
              · cases h : featureAt s.regs .FEAT_LS64_ACCDATA with
                | false => rfl
                | true => exact absurd (H.ls64Dep (Or.inr h)) (by rw [hs]; decide))⟩)
          (fun tw _ h => timedWait_runOK2_of_premise hWriteFpOK hWriteDisj ha64 hI tw (timedWaitArgs tw hI h))
          (fun op hne h => sysCalls op hne hWriteFpOK hWriteDisj ha64 hI h)
          (fun op hne hnt h => userSysOtherCalls op hne hnt hWriteFpOK hWriteDisj ha64 hBacked (hIntU hI) hI h)
          (fun op h => debugCalls op hWriteFpOK hWriteDisj ha64 hI h)
          (failDsbTransaction hI)
          (let hO := otherCalls hWriteFpOK hWriteDisj ha64 hI
           ⟨fun op _ hq => hO.1 op hq, fun op _ hq => hO.2.1 op hq, hO.2.2⟩))
      (fun c u _ hI hQ hT =>
        runOK2_weaken_taken (E2 := fun _ => True) (fun _ _ => trivial) <|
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
        · exact raiseOK2_untaken (fun _ h => h.1.1) e u (by simp [hP]) hI)
      (cs.prog real d.fields)
      (hViewQuiet real cs hcs d.fields)
      (d.witness.effects.writes_ok cs hcs real d.fields)
      (d.witness.effects.calls_ok cs hcs real d.fields)
      (hRaisesAllowed real cs hcs d.fields)
      (drawsSafe inv d.form d.witness hInv real cs hcs d.fields)
      (hCallArgs real cs hcs d.fields)
      sX hStart
  revert hRunOK
  rcases (cs.prog real d.fields).run sX with ⟨_, t⟩ | ⟨e, t⟩
  · exact fun h => ⟨h.1, hX sX t h⟩
  · cases e with
    | User e => exact fun h => h.1
    | _ => exact fun h => h.elim

/-- **P1, retire frame.** A normal end in `ExecW sX` keeps `__ThisInstrEnc = A64` and `ShouldAdvanceIT = false`. -/
theorem execW_retireX (sX t : IsaWitness.Std.State) (h : ExecW sX t) :
    Register.__ThisInstrEnc.get t.regs = .__A64 ∧ Register.ShouldAdvanceIT.get t.regs = false :=
  ⟨h.2.1.2, h.2.2.2.1⟩

/-- **S3 part (c), version 2, from the per-form outcome.** -/
theorem partFormEndV2_of_formRunV2
    (h : ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses) (d : DecodedForm inv),
      FormRunOutcomeV2 real inv (fun _ => True) d) :
    PartFormEndV2 := by
  intro real _ _ inv s cfg acc H sF sX drawn w hR d henc hl c hc hU hE hM hctx
  have hr := h real inv d s cfg acc H sF sX drawn w hR henc hl c hc hU hE hM trivial hctx
  revert hr
  rcases (c.prog real d.fields).run sX with ⟨_, sR⟩ | ⟨e, tE⟩
  · exact fun hr => Or.inl ⟨sR, rfl, ((cycleExecReady_iff sR).1 hr.1).1.user.el0⟩
  · cases e with
    | User e => exact fun hr => Or.inr ⟨e, tE, rfl, hr⟩
    | _ => exact fun hr => hr.elim

/-- **End-state readiness on a normal end, version 2** (the twin of `formRun_ok_cycleExecReady`, for retire R2). -/
theorem formRunV2_ok_cycleExecReady {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {X : IsaWitness.Std.State → Prop} {d : DecodedForm inv} (h : FormRunOutcomeV2 real inv X d)
    {s : IsaWitness.Std.State} {cfg : Translate.Cfg} {acc : AccessDescriptor} (H : S3Hyp inv s cfg acc)
    {sF sX : IsaWitness.Std.State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hR : ReachExec s sF sX drawn w) (henc : d.witness.spec.encode d.fields = w) (hl : LdxpOverlap128Word w = false)
    (c : Case d.witness.spec.Fields) (hc : c ∈ d.witness.spec.cases) (hU : UserReady d.form sX)
    (hX : CycleExecReady sX) (hM : Mem.Store.MemPremises sX) (hx : X sX) (hctx : c.ctx.Holds sX.regs)
    (sR : IsaWitness.Std.State) (hrun : (c.prog real d.fields).run sX = .ok () sR) : CycleExecReady sR ∧ X sR := by
  have hr := h s cfg acc H sF sX drawn w hR henc hl c hc hU hX hM hx hctx
  rw [hrun] at hr
  exact hr

/-! ### Negative controls: `FormRunResultV2` is not trivially true -/

/-- A model error (here an assertion failure) is never an allowed result. -/
theorem formRunResultV2_not_assertion (X : IsaWitness.Std.State → Prop) (t : IsaWitness.Std.State) (m : String) :
    ¬ FormRunResultV2 X (.error (.Assertion m) t) := fun h => h

/-- A normal end needs the frame `X`: with `X := False` no normal end is allowed. -/
theorem formRunResultV2_ok_needs_X (t : IsaWitness.Std.State) :
    ¬ FormRunResultV2 (fun _ => False) (.ok () t) := fun h => h.2

end

end IsaWitness.Std.Cycle.Proof

