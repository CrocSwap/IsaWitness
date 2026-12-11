module
public import IsaWitness.Std.Cycle.Proof.S3GapReadArgs
public import IsaWitness.Std.Cycle.Proof.S3PartTakenCensus
import all IsaWitness.Std.Cycle.Proof.S3PartTakenCensus
public import IsaWitness.Std.Cycle.Proof.S3PartStmts
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Cycle.Proof.S3TimedWaitEl3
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
public import IsaWitness.Std.Cycle.Proof.S3CensusFp
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.Proof.S3CensusFp
import IsaWitness.Std.Cycle.Proof.S3PartTakenBridge
public import IsaWitness.Std.Cycle.Proof.S3GapCtx
public import IsaWitness.Std.Cycle.Proof.S3EsbScope

/-! # S3 part-taken with the run-level memory scope exclusion (decision 159.3)

The per-call memory residual of decisions 111/121 (a call condition over every VA) was false; it was replaced by a
SCOPE exclusion on the run (`MemScopeQ`). Both of its parts are now discharged, so `MemScopeQ` is `True`: accesses straddling VA bit 55 fault at
their first byte under the kernel's `E0PD1` (plan item 3.6), and ordered `.readP` calls outside the AdvSIMD 16-byte
halves have their own call premises (plan item 3.7, decision 224; `S3GapStraddleArgs`). The land scope `LandScopeQ`
no longer names it (decision 239); it is kept for the statements that do. `s3_partTaken_of_gaps2_scoped` is `s3_partTaken_of_gaps2` with the
census at `Q`, the gaps at `P`, and `Q ∧ MemScopeQ → P`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- The run-level memory scope (decision 159.3), retired by plan items 3.6 / 3.7 (decisions 210 / 224): it holds of
every call. -/
@[expose] def MemScopeQ : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop
  | _, _, _ => True

/-- `MemScopeQ` holds of every call. -/
theorem memScopeQ_holds {α : Type} (u : IsaWitness.Std.State) (c : Call α) : MemScopeQ u c := trivial

/-- Two call conditions, proved separately on the same program and guard, hold together. -/
theorem Prog.CallArgs.and {Q S : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop} :
    ∀ {p : Prog} {G : Regs → Prop}, p.CallArgs Q G → p.CallArgs S G →
      p.CallArgs (fun u c => Q u c ∧ S u c) G
  | .done, _, _, _ => by simp only [Prog.CallArgs]
  | .setRegs _ _ _ _, _, h, h' => by simp only [Prog.CallArgs] at h h' ⊢; exact Prog.CallArgs.and h h'
  | .bump _ _, _, h, h' => by simp only [Prog.CallArgs] at h h' ⊢; exact Prog.CallArgs.and h h'
  | .skip _ _, _, h, h' => by simp only [Prog.CallArgs] at h h' ⊢; exact Prog.CallArgs.and h h'
  | .peek _ _, _, h, h' => by simp only [Prog.CallArgs] at h h' ⊢; exact fun v => Prog.CallArgs.and (h v) (h' v)
  | .choose _ _ _, _, h, h' => by simp only [Prog.CallArgs] at h h' ⊢; exact fun v => Prog.CallArgs.and (h v) (h' v)
  | .test _ _ _, _, h, h' => by
    simp only [Prog.CallArgs] at h h' ⊢; exact ⟨Prog.CallArgs.and h.1 h'.1, Prog.CallArgs.and h.2 h'.2⟩
  | .call _ _, _, h, h' => by
    simp only [Prog.CallArgs] at h h' ⊢
    exact ⟨fun s hs => ⟨h.1 s hs, h'.1 s hs⟩, fun v => Prog.CallArgs.and (h.2 v) (h'.2 v)⟩
  | .raise _, _, _, _ => by simp only [Prog.CallArgs]


/-- **(d-taken), run-scoped (decisions 159.3, 160).** `PartTaken` for runs whose executing case program meets the call
predicate `S` at every call (`RunScope S`: a SCOPE EXCLUSION on the actual run, card rows). -/
@[expose] def PartTakenScopedBy (S : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop) : Prop :=
  ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg)
    (acc : AccessDescriptor), S3Hyp inv s c acc →
    ∀ sF sX sExec drawn w (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s sF sX drawn w → ExecForm real inv w sX sExec d cs →
      (cs.prog real d.fields).CallArgs S (fun _ => True) →
    ∀ tE, (cs.prog real d.fields).run sExec = .error (.User (.Error_ExceptionTaken ())) tE →
      tE.regs.PSTATE.EL ≠ 0#2 →
      ∃ t cls, ExceptionOutcomeTaken (takenWrites d.witness.effects.writes ++ callWrites d.witness.effects.calls ++ [.bInt .SEE]) cls sX tE ∧
        SyncEnd tE t ∧ EdscrOk t

/-- A form with a `timedWait` call writes the wait state (`callKindWrites .timedWait`, cleanup 3.4). -/
theorem waitState_mem_callWrites {cs : List CallKind} (h : CallKind.timedWait ∈ cs) {l : Loc} (hl : l ∈ waitStateLocs) :
    l ∈ callWrites cs := by
  unfold callWrites
  have : l ∈ cs.flatMap callKindWrites := List.mem_flatMap.2 ⟨_, h, by simpa [callKindWrites, waitStateLocs] using hl⟩
  simpa [List.mem_eraseDups] using this

/-- `CallArgs` is monotone in the call condition. -/
theorem Prog.CallArgs.monoQ {Q P : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop}
    (h : ∀ {α : Type} (u : IsaWitness.Std.State) (c : Call α), Q u c → P u c) :
    ∀ {p : Prog} {G : Regs → Prop}, p.CallArgs Q G → p.CallArgs P G
  | .done, _, _ => by simp only [Prog.CallArgs]
  | .setRegs _ _ _ _, _, hq => by simp only [Prog.CallArgs] at hq ⊢; exact Prog.CallArgs.monoQ h hq
  | .bump _ _, _, hq => by simp only [Prog.CallArgs] at hq ⊢; exact Prog.CallArgs.monoQ h hq
  | .skip _ _, _, hq => by simp only [Prog.CallArgs] at hq ⊢; exact Prog.CallArgs.monoQ h hq
  | .peek _ _, _, hq => by simp only [Prog.CallArgs] at hq ⊢; exact fun v => Prog.CallArgs.monoQ h (hq v)
  | .choose _ _ _, _, hq => by simp only [Prog.CallArgs] at hq ⊢; exact fun v => Prog.CallArgs.monoQ h (hq v)
  | .test _ _ _, _, hq => by
    simp only [Prog.CallArgs] at hq ⊢; exact ⟨Prog.CallArgs.monoQ h hq.1, Prog.CallArgs.monoQ h hq.2⟩
  | .call _ _, _, hq => by
    simp only [Prog.CallArgs] at hq ⊢
    exact ⟨fun s hs => h _ _ (hq.1 s hs), fun v => Prog.CallArgs.monoQ h (hq.2 v)⟩
  | .raise _, _, _ => by simp only [Prog.CallArgs]


theorem s3_partTaken_of_gaps2_scoped {Q P S : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop}
    -- **Gap 1a (Census — `ct-1` `S3Census` & open census forms)**: per-form `Writes ⊆ s3DataLocs`,
    -- `WriteFpOK`/`Pairwise Disj` on `writes.insert SEE`, `ViewQuiet entryReadLocs`, `Raises`,
    -- and `CallArgs Q`.
    (census : ∀ (inv : InventoryWitnesses) (s : IsaWitness.Std.State) (c : Translate.Cfg)
      (acc : AccessDescriptor), S3Hyp inv s c acc → PartTakenInventoryCensus2 Q inv)
    -- **Gap 1b (draw safety, per program: `Prog.DrawsSafe`, the corrected `prog_runOK_execInv` premise)**.
    -- **Scope link (decision 159.3)**: the census condition together with the run scope gives the gap condition.
    (hP : ∀ {α : Type} (u : IsaWitness.Std.State) (c : Call α), Q u c → S u c → P u c)
    (drawsSafe : ∀ (inv : InventoryWitnesses) (s : IsaWitness.Std.State) (c : Translate.Cfg)
      (acc : AccessDescriptor), S3Hyp inv s c acc → ∀ (f : Form) (w : FormWitness f), inv f = some w →
      ∀ (real : Type) [SailReal real] [SailReal.Laws real] (cs : Case w.spec.Fields), cs ∈ w.spec.cases →
        ∀ fields, (cs.prog real fields).DrawsSafe)
    -- **Gap 1c (SEE-retry `ExecInvW` preservation)**: a shadowing form that raises `Error_See` from `sX`
    -- to `sExec` preserves `ExecInv` and modifies only `Register.SEE` (proved for all 3 shadowing families
    -- in `S3SeeRetry`).
    (seeRetryInv : ∀ {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
      {s0 : IsaWitness.Std.State} {c0' : Translate.Cfg} {acc0 : AccessDescriptor}
      {w : BitVec 32} {sX sExec : IsaWitness.Std.State} {d0 : DecodedForm inv}
      {c0 : Case d0.witness.spec.Fields} {e : exception},
      S3Hyp inv s0 c0' acc0 → classify inv w = some d0 → c0 ∈ d0.witness.spec.cases → c0.ctx.Holds sX.regs →
      (c0.prog real d0.fields).run sX = .error (.User e) sExec → IsSEE e = true →
      ExecInv sX sX → ExecInvW [.bInt .SEE] sX sExec)
    -- **Gap 3 (`Exc` call arguments — Q-side `ExcArgsOK` + EL3 disjuncts; all 10 `Exc` constructors wired)**.
    (excArgs : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (e : Exc),
      ExecInvW W sX u → P u (.exc e) → ExcCallPremise u e ∨ EL3TrapCallR u e)
    -- **Gap 3b (EL3 synchronous trap calls — `EL3TrapCallR` = `S3El3Traps.EL3TrapCall` ∨ `EL3RouteTrap` (userSys FP,
    -- WFx); provable under signed `el = 3#2`; also handed to the `userSys` / `sys` terminal gaps as `EL3TrapsAt`)**.
    (el3Traps : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (e : Exc),
      GapCtx W sX →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → ExecInvW W sX u →
      EL3TrapCallR u e → RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) ((Call.exc e).run u))
    -- **Gap 4 (`Mem.Call.read`/`readP` call arguments)**.
    (memReadArgs : ∀ {W : Footprint} {sX u : IsaWitness.Std.State},
      GapCtx W sX →
      DataMemoryBacked sX → ExecInvW W sX u →
      (∀ va n acc, P u (.mem (.read va n acc)) → MemReadPremise u va n acc) ∧
      (∀ va n acc pair, P u (.mem (.readP va n acc pair)) → MemReadPPremise u va n acc pair))
    -- **Gap 5 (`Mem.Call.write`/`writeP`/`writePO` call arguments & `StorePost` tags)**.
    (memStoreArgs : ∀ {W : Footprint} {sX u : IsaWitness.Std.State},
      GapCtx W sX → WriteFpOK W → sX.regs.PSTATE.nRW = 0#1 →
      DataMemoryBacked sX → ExecInvW W sX u →
      (∀ va n acc v, P u (.mem (.write va n acc v)) → MemWritePremise u va n acc v) ∧
      (∀ va n acc pair v, P u (.mem (.writeP va n acc pair v)) → MemWritePPremise u va n acc pair v) ∧
      (∀ va n acc pair hi v, P u (.mem (.writePO va n acc pair hi v)) → MemWritePOPremise u va n acc pair hi v))
    -- **Gap 6 (`Mem.Call.atomic` call arguments & tags)**.
    (memAtomicArgs : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} {k : Nat}
      (va : BitVec 64) (cmp op : BitVec k) (acc : AccessDescriptor),
      GapCtx W sX →
      DataMemoryBacked sX → ExecInvW W sX u → P u (.mem (.atomic va cmp op acc)) →
        MemAtomicPremise u va cmp op acc)
    -- **Gap 7 (`Mem.Call.setExclusive`/`exclusivePass` call arguments & `__ExclusiveMonitorSet ∈ W`)**.
    (memExclusiveArgs : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (va : BitVec 64) (size : Int),
      GapCtx W sX →
      W.Pairwise Exception.Disj → DataMemoryBacked sX → Mem.Store.MemPremises sX → ExecInvW W sX u →
      (Loc.bBool .__ExclusiveMonitorSet ∈ W → P u (.mem (.setExclusive va size)) →
        MemSetExclusivePremise W u va size) ∧
      (P u (.mem (.exclusivePass va size)) → MemExclusivePassPremise u va size))
    -- **Gap 8 (`Mem.Call.gcsPush`/`gcsPop` guard: `gcsPushAt u.regs = true`, contradicted by `S3GcsUnreachable`)**.
    (memGcsGuard : ∀ {W : Footprint} {sX u : IsaWitness.Std.State},
      ExecInvW W sX u →
      (∀ v, P u (.mem (.gcsPush v)) → gcsPushAt u.regs = true) ∧
      (∀ v kind, P u (.mem (.gcsPop v kind)) → gcsPushAt u.regs = true))
    -- **Gap 9 (Open `Mem.Call` kinds — RCW/MTE tags vacuous via Q; LS64 unreachable via `ls64Out` + census field 7)**.
    (memOpenKinds : ∀ {W : Footprint} {sX u : IsaWitness.Std.State},
      GapCtx W sX →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX →
      ExecInvW W sX u →
      (∀ {k : Nat} (va : BitVec 64) (cmp op : BitVec k) (acc : AccessDescriptor),
        P u (.mem (.atomicRCW va cmp op acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.atomicRCW va cmp op acc)).run u)) ∧
      (∀ va acc, P u (.mem (.tagRead va acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.tagRead va acc)).run u)) ∧
      (∀ va acc tag, P u (.mem (.tagWrite va acc tag)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.tagWrite va acc tag)).run u)) ∧
      (∀ va acc, featureAt u.regs .FEAT_LS64 = false → P u (.mem (.load64B va acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.load64B va acc)).run u)) ∧
      (∀ va v acc, featureAt u.regs .FEAT_LS64 = false → P u (.mem (.store64B va v acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.store64B va v acc)).run u)) ∧
      (∀ va v acc, featureAt u.regs .FEAT_LS64_V = false ∧ featureAt u.regs .FEAT_LS64_ACCDATA = false →
        P u (.mem (.store64BRet va v acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.store64BRet va v acc)).run u)))
    -- **Gap 10 (`UserSysOp.timedWait`; decision 147: the EL3 `TWE`/`TWI` trap is an allowed outcome
    -- (`S3TimedWaitEl3`, decision 111 option B), so only `waitStateLocs ⊆ W` is left)**.
    -- **Gap 11 (non-terminal `Call.sys`: `accessCheck`, `instr`, `instrR`, `instr128`, `read128`, `write128`; strong
    -- shape)**.
    (sysCalls : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : SysOp), GapCtx W sX → ¬ PartTakenTerm (Call.sys op) →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → ExecInvW W sX u →
      P u (.sys op) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.sys op).run u))
    -- **Gap 11T (`Call.sys (.writePState ..)`, the form's last call — terminal shape via `prog_runOK_execInvTS`;
    -- burn-5 `SysGen.sys_writePState_runOK2`)**: a PSTATE write changes entry reads, so only `ExecW sX` holds after it.
    (sysCallsT : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (field : PSTATEField) (operand : BitVec 4),
      GapCtx W sX →
      ExecInvW W sX u → P u (.sys (.writePState field operand)) →
      RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys (.writePState field operand)).run u))
    -- **Gap 11R (generic `Call.sys (.read ..)` / `(.write ..)` as the form's last call — terminal shape; pipeline's
    -- per-register `Pt` lemmas)**.
    (sysRegCallsT : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : SysOp), GapCtx W sX → PartTakenTerm (Call.sys op) →
      (∀ f o, op ≠ .writePState f o) →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX →
      UserView.CycleInterruptEntryConfig u.regs → EL3TrapsAt W sX → ExecInvW W sX u → P u (.sys op) →
      RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys op).run u))
    -- **Gap 12 (Non-`timedWait`, non-terminal `Call.userSys`: `dcZva`; strong shape)**.
    (userSysOtherCalls : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : UserSysOp),
      GapCtx W sX →
      (∀ tw, op ≠ .timedWait tw) → ¬ PartTakenTerm (Call.userSys op) →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX →
      UserView.CycleInterruptEntryConfig u.regs →
      ExecInvW W sX u → P u (.userSys op) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.userSys op).run u))
    -- **Gap 12T (terminal `Call.userSys`: `read`, `write`, `msrImm`, `keyed`, `hint` as the form's last call;
    -- `S3UserSysReg` / `S3UserSysHint`'s `Pt` shape, boss bdbf). The interrupt-entry configuration (`S3Hyp.intCfg`,
    -- features constant) is threaded in for ESB (boss c64d); a plain WFE / WFI gets its `HintWaitPremise` (boss fdef)**.
    (userSysCallsT : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : UserSysOp),
      GapCtx W sX →
      PartTakenTerm (Call.userSys op) →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX →
      UserView.CycleInterruptEntryConfig u.regs →
      EL3TrapsAt W sX → ExecInvW W sX u → (op = .hint .SystemHintOp_ESB → EsbCallFacts u.regs) → P u (.userSys op) →
      RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.userSys op).run u))
    -- **Gap 13 (`Call.debug` — rows 9–10)**.
    (debugCalls : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : DebugOp),
      GapCtx W sX →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → ExecInvW W sX u →
      P u (.debug op) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.debug op).run u))
    -- **Gap 14 (`Call.failDsbTransaction` — rows 11–12, unreachable under `FEAT_TME = false`)**.
    (failDsbTransaction : ∀ {W : Footprint} {sX u : IsaWitness.Std.State},
      GapCtx W sX →
      ExecInvW W sX u → P u .failDsbTransaction →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) (Call.failDsbTransaction.run u))
    -- **Gap 15 (Remaining non-exc call classes: `profile`, `pac`, `query`, `defect`)**.
    (otherCalls : ∀ {W : Footprint} {sX u : IsaWitness.Std.State},
      GapCtx W sX →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → ExecInvW W sX u →
      EL3TrapsAt W sX →
      (∀ op, P u (.profile op) → (∀ l ∈ CycleAmbient.tail, l ∈ W) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.profile op).run u)) ∧
      (∀ op, P u (.pac op) → Loc.field .RC ∈ W →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.pac op).run u)) ∧
      (∀ {α : Type} (q : RegQuery α), P u (.query q) → LdstKit.BigEnd.bigEndPre u.regs → q.pre u.regs) ∧
      (∀ d, P u (.defect d) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.defect d).run u))) :
    PartTakenScopedBy S := by
  intro real _ _ inv s c acc H sF sX sExec drawn w d cs hReach hExecF hScope tE hRun hNeEl0
  have hEsbR := esbRunR_callArgs H hReach hExecF
  obtain ⟨hcs, _, hExecArm⟩ := hExecF
  have hInv : inv d.form = some d.witness := d.inInv
  obtain ⟨⟨hSets, _, hDedup, hWriteDisj, hNodup⟩, hViewQuiet, hRaisesAllowed, hCallArgs, hLs64Calls⟩ :=
    census inv s c acc H d.form d.witness hInv
  obtain ⟨hExec, hBacked, ha64, hFIX⟩ := reachExec_execInv H hReach
  -- (e1) readiness at decode (`s3_partReadyExec`) gives the memory configuration at `sX`.
  have hMemX : Mem.Store.MemPremises sX := hExecArm.elim
    (fun h => (s3_partReadyExec inv s c acc H sF sX drawn w d hReach h.1).2.2.2)
    (fun ⟨d0, _, _, hcl, _⟩ => (s3_partReadyExec inv s c acc H sF sX drawn w d0 hReach hcl).2.2.2)
  have hFeatS : ∀ f, featureAt sX.regs f = featureAt s.regs f := fun f => by simp only [featureAt, hFIX]
  have hIntU : ∀ {W : Footprint} {u : IsaWitness.Std.State}, ExecInvW W sX u →
      UserView.CycleInterruptEntryConfig u.regs := fun hI =>
    ⟨hI.1.1.2.1.1.1, ((execInvW_featureAt_eq hI _).trans (hFeatS _)).trans H.intCfg.2.1, hI.1.1.2.1.1.2.1,
      ((execInvW_featureAt_eq hI _).trans (hFeatS _)).trans H.intCfg.2.2.2⟩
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
  let W' : Footprint := execWritesFp (censusWritesNC d.witness ++ callWrites d.witness.effects.calls)
  have hWriteDisj : W'.Pairwise Exception.Disj := hWriteDisj
  have hWriteFpOK : WriteFpOK W' := ⟨hDedup, hWriteDisj, hNodup⟩
  -- l6-2's `GapCtx` at the census footprint: the run reaches `sX` from an `S3Hyp` start, and `W'` has gap shape
  have hCtx : GapCtx W' sX :=
    gapCtx_of_run H hReach (censusWritesNC d.witness) d.witness.effects.calls (fun l hl => censusWritesNC_gap hl)
  have hEL3 : EL3TrapsAt W' sX := fun _ e hIt h => el3Traps e hCtx hWriteFpOK hWriteDisj ha64 hIt h
  have hStart : ExecInvW W' sX sExec := by
    rcases hExecArm with ⟨_, hEq⟩ | ⟨d0, c0, e0, hcl0, hc0, hctx0, hrun0, hsee0, _, _⟩
    · rw [hEq]; exact ⟨hExec, Exception.restore_self W' sX.regs⟩
    · have hSeeInv : ExecInvW [.bInt .SEE] sX sExec :=
        seeRetryInv H hcl0 hc0 hctx0 hrun0 hsee0 hExec
      refine ⟨hSeeInv.1, ?_⟩
      have hPerm : W'.Perm (.bInt .SEE :: W'.erase (.bInt .SEE)) :=
        List.perm_cons_erase (see_mem_execWritesFp _)
      rw [Exception.restore_perm hPerm hWriteDisj]
      change Footprint.restore ([Loc.bInt .SEE] ++ W'.erase (.bInt .SEE)) sX.regs sExec.regs = sX.regs
      rw [Exception.restore_append, hSeeInv.2, Exception.restore_self]
  have hRunOK : RunOK (ExecW sX) (fun t => t.regs.PSTATE.EL ≠ 0#2 → ExcTakenDone W' sX t)
      ((cs.prog real d.fields).run sExec) :=
    prog_runOK_execInvTS_sets (Term := PartTakenTerm) sX W' hWriteDisj
      (fun c u hk hI hQ hNT =>
        runOK2_weaken_taken (E2 := fun t => t.regs.PSTATE.EL ≠ 0#2 → ExcTakenDone W' sX t)
          (fun _ h hne => h.elim id fun h0 => absurd h0.2 hne) <|
        call_runOK2_of_gaps hWriteFpOK hWriteDisj ha64 hBacked c hk hI hQ.1 hNT
          (fun e h => excArgs e hI h)
          (fun e h => el3Traps e hCtx hWriteFpOK hWriteDisj ha64 hI h)
          (memReadArgs hCtx hBacked hI)
          (memStoreArgs hCtx hWriteFpOK ha64 hBacked hI)
          (fun va cmp op acc h => memAtomicArgs va cmp op acc hCtx hBacked hI h)
          (fun va sz => ⟨fun hk hq => (memExclusiveArgs va sz hCtx hWriteDisj hBacked hMemX hI).1
              (mem_execWritesFp_of_mem (List.mem_append_right _ (monitor_mem_callWrites hk))) hq,
            (memExclusiveArgs va sz hCtx hWriteDisj hBacked hMemX hI).2⟩)
          (memGcsGuard hI)
          (let hOpen := memOpenKinds hCtx hWriteFpOK hWriteDisj ha64 hBacked hI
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
          (fun tw hk _ => timedWait_runOK2_el3 hWriteFpOK hWriteDisj
            (fun _ hl => mem_execWritesFp_of_mem (List.mem_append_right _ (waitState_mem_callWrites hk hl))) ha64 hI hEL3 tw)
          (fun op hne h => sysCalls op hCtx hne hWriteFpOK hWriteDisj ha64 hI h)
          (fun op hne hnt h => userSysOtherCalls op hCtx hne hnt hWriteFpOK hWriteDisj ha64 hBacked (hIntU hI) hI h)
          (fun op h => debugCalls op hCtx hWriteFpOK hWriteDisj ha64 hI h)
          (failDsbTransaction hCtx hI)
          (let hO := otherCalls hCtx hWriteFpOK hWriteDisj ha64 hI hEL3
           ⟨fun op hk hq => hO.1 op hq
              (fun l hl => mem_execWritesFp_of_mem (List.mem_append_right _ (profile_mem_callWrites hk hl))),
            fun op hk hq => hO.2.1 op hq
              (mem_execWritesFp_of_mem (List.mem_append_right _ (rc_mem_callWrites hk))), hO.2.2⟩))
      (fun c u _ hI hQ hT =>
        runOK2_weaken_taken (E2 := fun t => t.regs.PSTATE.EL ≠ 0#2 → ExcTakenDone W' sX t)
          (fun _ h hne => h.elim id fun h0 => absurd h0.2 hne) <|
        callT_runOK2_of_gaps c hQ hT (fun f o h => sysCallsT f o hCtx hI h.1)
          (fun op ht hne h => sysRegCallsT op hCtx ht hne hWriteFpOK hWriteDisj ha64 hBacked (hIntU hI) hEL3 hI h.1)
          (fun op ht h => userSysCallsT op hCtx ht hWriteFpOK hWriteDisj ha64 hBacked (hIntU hI) hEL3 hI (esbFacts_of_runR hI h.2) h.1))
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
      (hSets real cs hcs d.fields)
      (d.witness.effects.calls_ok cs hcs real d.fields)
      (hRaisesAllowed real cs hcs d.fields)
      (drawsSafe inv s c acc H d.form d.witness hInv real cs hcs d.fields)
      (Prog.CallArgs.and (Prog.CallArgs.monoQ (fun u c hc => hP u c hc.1 hc.2) (Prog.CallArgs.and (hCallArgs real cs hcs d.fields) hScope)) hEsbR)
      sExec hStart
  rw [hRun] at hRunOK
  have hDoneW' : ExcTakenDone W' sX tE := by
    have h := (by simpa [RunOK, IsExceptionTaken] using hRunOK.2 : tE.regs.PSTATE.EL ≠ 0#2 → ExcTakenDone W' sX tE)
    exact h hNeEl0
  obtain ⟨cls, hout, t, hsync, hedscr⟩ := excTakenDone_of_insert_see hWriteDisj hDoneW'
  -- decision 112: the census footprint drops census writes that are call writes; widen back by monotonicity
  refine ⟨t, cls, exceptionOutcomeTaken_mono (fun x hx => ?_) hout, hsync, hedscr⟩
  rw [← censusWrites_eq_taken]
  simp only [List.mem_append, censusWritesNC, List.mem_filter] at hx ⊢
  rcases hx with (⟨h, -⟩ | h) | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h


end

end IsaWitness.Std.Cycle.Proof
