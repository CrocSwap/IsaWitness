/-
Gap 12T `userSysCallsT` (decision 111), fresh-tree names. UNCOMPILED: no built fresh tree, and the old tree lacks
S3EsbMain / S3El3RouteDischarge (and was rebuilding its S3 import chain on every probe, 175 s timeouts).

Target (S3PartTaken.lean:831-836), with H1 applied (the `(∀ h, op = .hint h → HintWaitPremise W h)` premise removed):

    ∀ {W sX u} (op : UserSysOp), PartTakenTerm (Call.userSys op) →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX →
      UserView.CycleInterruptEntryConfig u.regs → EL3TrapsAt W sX → ExecInvW W sX u → Q u (.userSys op) →
      RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.userSys op).run u)

Rows (PartTakenTerm userSys: read, write, msrImm, keyed, hint; S3TakenQ.lean:79-83):
  read r     6/6 producers: S3UserSysReg.lean:563/578/595/612 (nzcv/tpidr/tpidrro/dczid), S3UserSysFp.lean:110/124
             (fpcr/fpsr, need `FpEl3Trap W sX` = `fpEl3Trap_of_el3TrapsAt` S3El3RouteDischarge.lean:72).
  write r    4/6: S3UserSysReg.lean:756/778 (nzcv/tpidr), S3UserSysFp.lean:137/154 (fpcr/fpsr).
             MISSING: tpidrro_el0, dczid_el0 (read-only at EL0; Q = True lets them through). See PROPOSAL Q12b.
  keyed      NEW here: the run equation of `sysRow_run_eq_userSysReg` (S3UserSysHint.lean:39) + read/write rows.
  msrImm     NEW here: the access check is a no-op (`checkSystemAccess_run`), the rest is literally
             `(Call.sys (.writePState field operand)).run` = burn-5's Gap 11T. Needs the 11T field clause on Q (Q12c).
  hint       NOP YIELD SEV DGH PSB TSB GCSB CLRBHB CSDB: `hint_*_ps` (S3UserSysHint.lean:58-98) via `pt_of_ps`;
             SEVL BTI CHKFEAT: `hint_*_pt` (:155/162/186); ESB: `hintEsbCall_runOK2` (S3EsbMain.lean:235) needs
             `EsbCallFacts u.regs` (S3EsbWiring.lean:34) -- word-scoped, see Q12d; WFE/WFI: H1 lemmas
             `hintWfeCallT_runOK2` / `hintWfiCallT_runOK2` (task 4, HintWaitPt.lean); WFET/WFIT as a plain hint:
             `Unreachable ()` = `assert false` (model Fn/M0024.lean:510) -> RunOK2 False: FALSE under Q = True, see Q12a.

DECISION 115 accepted Q12a-d. Q12a-c are in PartTakenQ at port db975ea (S3TakenQ:228-232, text checked: hint
`op ≠ WFET ∧ op ≠ WFIT`, write `r.writable = true`, msrImm repeats the writePState clause); the dispatcher reads
them from `hQ`. The original proposals
(PartTakenQ clauses, S3TakenQ.lean:141; all form-local, so ct-1's census CallArgs proves them per form):
  Q12a  `.userSys (.hint op) => op ≠ .SystemHintOp_WFET ∧ op ≠ .SystemHintOp_WFIT` (Hint/Defs.lean `kind` and
        FixedHints never emit them; the timed forms use `.timedWait`).
  Q12b  `.userSys (.write r _) => r.writable = true` (keyed rows carry it in `SysRow.el0`; direct MSR forms only for
        writable selectors) -- or prove the two UNDEFINED rows (`autoGenWrite_tpidrro`, `autoGenWrite_dczid`).
  Q12c  `.userSys (.msrImm _ _ _ f _) =>` the `.sys (.writePState f _)` clause (S3TakenQ.lean:187-189).
  Q12d  ESB: `EsbCallFacts u.regs` is NOT form-local (it comes from the fetched word, `esbCallFacts_reachExec` /
        `esbCallFacts_execInvW`, S3EsbWiring.lean:72/125); thread it as a dispatcher premise
        `op = .hint .SystemHintOp_ESB → EsbCallFacts u.regs` supplied by the assembly (like `hIntU`).
-/
module
public import IsaWitness.Std.Cycle.Proof.S3PartTaken
public import IsaWitness.Std.Cycle.Proof.S3GapCtx
public import IsaWitness.Std.Cycle.Proof.S3UserSysReg
public import IsaWitness.Std.Cycle.Proof.S3UserSysFp
public import IsaWitness.Std.Cycle.Proof.S3UserSysHint
public import IsaWitness.Std.Cycle.Proof.S3EsbMain
public import IsaWitness.Std.Cycle.Proof.S3EsbWiring
public import IsaWitness.Std.Cycle.Proof.S3El3RouteDischarge
public import IsaWitness.Std.Cycle.Proof.S3WaitHintWfe   -- hintWfeCallT_runOK2 (H1)
public import IsaWitness.Std.Cycle.Proof.S3WaitHintWfi   -- hintWfiCallT_runOK2 (H1)
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat
import all IsaWitness.Std.Model.Run
import IsaWitness.Std.Model.EndOfDecode
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S3EsbWiring

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

variable {W : Footprint} {sX : IsaWitness.Std.State}

private theorem callT_of_pt {u : IsaWitness.Std.State} {m : SailM Unit} (h : Pt W sX m) (hI : ExecInvW W sX u) :
    RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) (m u) :=
  runOK2_weaken_taken (fun _ => callTaken_of_done) (pt_iff.1 h u hI)

/-- `AArch64_CheckSystemAccess` returns at the same state under `ExecInvW` (`HaveTME () = false`); the run form of
`ps_checkSystemAccess` (S3UserSysReg.lean:47). -/
theorem checkSystemAccess_run {u : IsaWitness.Std.State} (hI : ExecInvW W sX u)
    (op0 : BitVec 2) (op1 : BitVec 3) (crn crm : BitVec 4) (op2 : BitVec 3) (rt : BitVec 5) (read : BitVec 1) :
    AArch64_CheckSystemAccess op0 op1 crn crm op2 rt read u = .ok () u := by
  have hNoTme : featureAt u.regs .FEAT_TME = false := hI.1.1.2.1.1.2.1
  have hTme : HaveTME () u = .ok false u := by
    unfold HaveTME
    rw [feature_run, hNoTme]
  unfold AArch64_CheckSystemAccess
  simp only [bind, EStateM.bind, pure, EStateM.pure, hTme, Bool.false_eq_true, ↓reduceIte]

/-- **msrImm producer**: MSR <pstatefield>, #imm is the access check (a no-op here) then the 11T body. -/
theorem msrImm_runOK2 {u : IsaWitness.Std.State} (hI : ExecInvW W sX u)
    (op1 : BitVec 3) (crm : BitVec 4) (op2 : BitVec 3) (field : PSTATEField) (operand : BitVec 4)
    (hWP : RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys (.writePState field operand)).run u)) :
    RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.userSys (.msrImm op1 crm op2 field operand)).run u) := by
  have hEq : (Call.userSys (.msrImm op1 crm op2 field operand)).run u =
      (Call.sys (.writePState field operand)).run u := by
    show (do AArch64_CheckSystemAccess 0#2 op1 4#4 crm op2 31#5 0#1
             execute_aarch64_instrs_system_register_cpsr field operand : SailM Unit) u = _
    simp only [bind, EStateM.bind, checkSystemAccess_run hI]
    rfl
  rw [hEq]; exact hWP

/-- Read rows (all six selectors). -/
theorem userSysRead_callT (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (hT : EL3TrapsAt W sX)
    {u : IsaWitness.Std.State} (hI : ExecInvW W sX u) (r : UserSysReg) (t : BitVec 5) :
    RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.userSys (.read r t)).run u) := by
  cases r with
  | nzcv => exact callT_of_pt (userSysRead_nzcv_pt W sX t) hI
  | tpidr_el0 => exact callT_of_pt (userSysRead_tpidr_pt hW ha64 t) hI
  | tpidrro_el0 => exact callT_of_pt (userSysRead_tpidrro_pt hW ha64 t) hI
  | dczid_el0 => exact callT_of_pt (userSysRead_dczid_pt hW ha64 t) hI
  | fpcr => exact callT_of_pt (userSysRead_fpcr_pt hW ha64 (fpEl3Trap_of_el3TrapsAt hT) t) hI
  | fpsr => exact callT_of_pt (userSysRead_fpsr_pt hW ha64 (fpEl3Trap_of_el3TrapsAt hT) t) hI

/-- Write rows, writable selectors (Q12b). -/
theorem userSysWrite_callT (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (hT : EL3TrapsAt W sX)
    {u : IsaWitness.Std.State} (hI : ExecInvW W sX u) (r : UserSysReg) (hr : r.writable = true) (t : BitVec 5) :
    RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.userSys (.write r t)).run u) := by
  cases r with
  | nzcv => exact callT_of_pt (userSysWrite_nzcv_pt W sX t) hI
  | tpidr_el0 => exact callT_of_pt (userSysWrite_tpidr_pt hW ha64 t) hI
  | fpcr => exact callT_of_pt (userSysWrite_fpcr_pt hW ha64 (fpEl3Trap_of_el3TrapsAt hT) t) hI
  | fpsr => exact callT_of_pt (userSysWrite_fpsr_pt hW ha64 (fpEl3Trap_of_el3TrapsAt hT) t) hI
  | tpidrro_el0 => exact absurd hr (by decide)
  | dczid_el0 => exact absurd hr (by decide)

/-- **keyed producer**: a keyed row is a certified EL0 read, or a write of a writable selector (`SysRow.el0`). -/
theorem keyed_runOK2 (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (hT : EL3TrapsAt W sX)
    {u : IsaWitness.Std.State} (hI : ExecInvW W sX u) (row : SysRow) (t : BitVec 5) :
    RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.userSys (.keyed row t)).run u) := by
  obtain ⟨r, hkey, hdir⟩ := row.el0
  -- the run equation of `sysRow_run_eq_userSysReg` (S3UserSysHint.lean:39), kept here with its selector visible
  have hop0 : row.op0 = r.op0 := by simp only [SysRow.op0, UserSysReg.op0, hkey]
  have hop1 : row.op1 = r.op1 := by simp only [SysRow.op1, UserSysReg.op1, hkey]
  have hcrn : row.crn = r.crn := by simp only [SysRow.crn, UserSysReg.crn, hkey]
  have hcrm : row.crm = r.crm := by simp only [SysRow.crm, UserSysReg.crm, hkey]
  have hop2 : row.op2 = r.op2 := by simp only [SysRow.op2, UserSysReg.op2, hkey]
  cases hd : row.dir with
  | read =>
    have hEq : (Call.userSys (.keyed row t)).run = (Call.userSys (.read r t)).run := by
      simp only [Call.run, UserSysOp.run, SysRow.run, UserSysReg.access, hd,
        hop0, hop1, hcrn, hcrm, hop2, ↓reduceIte, reduceCtorEq, decide_true, decide_false]
    rw [hEq]; exact userSysRead_callT hW ha64 hT hI r t
  | write =>
    have hw : r.writable = true := hdir.resolve_left (by rw [hd]; exact fun h => SysDir.noConfusion h)
    have hEq : (Call.userSys (.keyed row t)).run = (Call.userSys (.write r t)).run := by
      simp only [Call.run, UserSysOp.run, SysRow.run, UserSysReg.access, hd,
        hop0, hop1, hcrn, hcrm, hop2, ↓reduceIte, reduceCtorEq, decide_true, decide_false]
    rw [hEq]; exact userSysWrite_callT hW ha64 hT hI r hw t

/-- Argument order = gaps2 `userSysCallsT` (ct-1/s3pt edac82c, S3PartTakenCensus:224) minus the H1-deleted
`HintWaitPremise`, plus `hWP` (gaps2 `sysCallsT` at this state: `fun f o => sysCallsT f o hC hI`) and `hEsb` last.

**The Gap 12T dispatcher** (H1: no `HintWaitPremise`; decision 115: Q12a-c read from `hQ`, Q12d a premise). -/
theorem userSysCallsT_gap {u : IsaWitness.Std.State} (op : UserSysOp) (_hC : GapCtx W sX)
    (hTerm : PartTakenTerm (Call.userSys op))
    (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (_hB : DataMemoryBacked sX) (hCfg : UserView.CycleInterruptEntryConfig u.regs) (hT : EL3TrapsAt W sX)
    (hI : ExecInvW W sX u) (hQ : PartTakenQ u (.userSys op))
    -- burn-5's Gap 11T at this state, in its gap shape: the assembly passes `fun f o => sysCallsT f o hC hI`
    (hWP : ∀ f o, PartTakenQ u (.sys (.writePState f o)) →
      RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys (.writePState f o)).run u))
    -- Q12d (decision 115): word-scoped, from the assembly via `esbCallFacts_reachExec`
    (hEsb : op = .hint .SystemHintOp_ESB → EsbCallFacts u.regs) :
    RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.userSys op).run u) := by
  cases op with
  | read r t => exact userSysRead_callT hW ha64 hT hI r t
  | write r t =>
    -- Q12b: `PartTakenQ u (.userSys (.write r _)) = (r.writable = true)`
    exact userSysWrite_callT hW ha64 hT hI r (by simpa only [PartTakenQ] using hQ) t
  | keyed row t => exact keyed_runOK2 hW ha64 hT hI row t
  | msrImm op1 crm op2 f o =>
    -- Q12c: the msrImm clause is the `.sys (.writePState f _)` clause
    exact msrImm_runOK2 hI op1 crm op2 f o (hWP f o (by simpa only [PartTakenQ] using hQ))
  | hint h =>
    cases h with
    | SystemHintOp_NOP => exact callT_of_pt (pt_of_ps (hint_nop_ps W sX)) hI
    | SystemHintOp_YIELD => exact callT_of_pt (pt_of_ps (hint_yield_ps W sX)) hI
    | SystemHintOp_SEV => exact callT_of_pt (pt_of_ps (hint_sev_ps W sX)) hI
    | SystemHintOp_DGH => exact callT_of_pt (pt_of_ps (hint_dgh_ps W sX)) hI
    | SystemHintOp_PSB => exact callT_of_pt (pt_of_ps (hint_psb_ps W sX)) hI
    | SystemHintOp_TSB => exact callT_of_pt (pt_of_ps (hint_tsb_ps W sX)) hI
    | SystemHintOp_GCSB => exact callT_of_pt (pt_of_ps (hint_gcsb_ps W sX)) hI
    | SystemHintOp_CLRBHB => exact callT_of_pt (pt_of_ps (hint_clrbhb_ps W sX)) hI
    | SystemHintOp_CSDB => exact callT_of_pt (pt_of_ps (hint_csdb_ps W sX)) hI
    | SystemHintOp_SEVL => exact callT_of_pt (hint_sevl_pt W sX) hI
    | SystemHintOp_BTI => exact callT_of_pt (hint_bti_pt W sX) hI
    | SystemHintOp_CHKFEAT => exact callT_of_pt (hint_chkfeat_pt W sX) hI
    | SystemHintOp_ESB =>
      obtain ⟨hA, hV, hInt⟩ := hEsb rfl
      exact hintEsbCall_runOK2 hI hCfg hA hV hInt
    | SystemHintOp_WFE => exact hintWfeCallT_runOK2 hW hWd ha64 hI (wfxEl3Trap_of_el3TrapsAt hW ha64 hT)
    | SystemHintOp_WFI => exact hintWfiCallT_runOK2 hW hWd ha64 hI (wfxEl3Trap_of_el3TrapsAt hW ha64 hT)
    -- Q12a: `PartTakenQ u (.userSys (.hint h)) = (h ≠ WFET ∧ h ≠ WFIT)`
    | SystemHintOp_WFET => exact absurd hQ (by simp [PartTakenQ])
    | SystemHintOp_WFIT => exact absurd hQ (by simp [PartTakenQ])
  | dcZva _ => exact absurd hTerm (by simp [PartTakenTerm])
  | timedWait _ => exact absurd hTerm (by simp [PartTakenTerm])

end

end IsaWitness.Std.Cycle.Proof
