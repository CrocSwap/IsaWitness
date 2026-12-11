/-
FRESH TREE (port 333c409 paths). Landing name: S3SysCalls.lean (S3PartTakenFinal imports it, see ct1-sysCalls-edit.diff).
SKELETON (af2, uncompiled; fresh-tree names). Gap 11 `sysCalls` of `s3_partTaken_final`.
Target statement: IsaWitnessF/IsaWitness/Std/Cycle/Proof/S3PartTaken.lean:802-805 (bound in S3PartTakenFinal.lean:36).

    (sysCalls : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : SysOp), ¬ PartTakenTerm (Call.sys op) →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → ExecInvW W sX u →
      Q u (.sys op) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.sys op).run u))

with `Q := PartTakenQ`, which is `SysScope op` on every non-`writePState` `.sys` call (S3TakenQ db975ea:227).

Boundary with burn-5 (decision 106): `PartTakenTerm` (S3TakenQ.lean:75-84). Terminal `.sys (.writePState ..)`
(11T, `sysCallsT`) and `.sys (.read ..)` / `.sys (.write ..)` (11R, `sysRegCallsT`) are burn-5's. This gap is exactly
`accessCheck`, `instr`, `instrR`, `instr128`, `read128`, `write128`. Note the `accessCheck` that precedes MRS/MSR
(Forms/System/Registers.lean:686,739) and MSR-immediate (Forms/System/ImmediateComplete.lean:309) is HERE, only
the following `.read`/`.write`/`.writePState` call is burn-5's.

AS STATED THE GAP IS NOT PROVABLE: the op arguments are arbitrary `Int`s and the existing call lemmas need
  * `ht  : 0 ≤ t ∧ t ≤ 31`                         (X_read is total only there),
  * `h01 : integer_subrange op0 1 0 = 0b01#2`       (SYS/SYSL/SYSP),
  * `himp : ¬ IMPDEF (op0 ∈ {01,11} ∧ CRn ∈ {11,15})` (signed scope `S3HypBase.noImpDefSys`, word level),
  * `hg  : SCR_EL3.GCSEn (sX) = 0#1`               (signed `S3HypBase.gcsEnRes0`, needs FEAT_GCS = false),
The first three are now `SysScope op`, the db975ea `PartTakenQ` clause (S1 adopted). `hg` comes from the
`GapCtx W sX` premise ct-1 adds to every W-quantified gap (75179cf), via `gcsEn_zero_of_gapCtx` below.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3PartTaken
public import IsaWitness.Std.Cycle.Proof.S3SysUnalloc        -- sysRegRead128_closed / sysRegWrite128_closed / sysInstr128_closed
public import IsaWitness.Std.Cycle.Proof.S3SysOpsWCall       -- sysInstr_call, autoGen_sysOpsW_call (GCSSS1/GCSPUSHM inside)
public import IsaWitness.Std.Cycle.Proof.S3RctxRestrict      -- opsWe.cfpRctx / dvpRctx / cppRctx / cospRctx
public import IsaWitness.Std.Cycle.Proof.S3UserSysReg        -- ps_checkSystemAccess
public import IsaWitness.Std.Cycle.Proof.S3SysGcsSysl     -- sysInstrR_call (G-C)
public import IsaWitness.Std.Cycle.Proof.S3GapCtx            -- GapCtx (l6-2/gapctx 75179cf)
public import IsaWitness.Std.Cycle.Proof.S3GcsUnreachable    -- noGcs_of_execFrame
public import IsaWitness.Std.Cycle.Proof.S3Fetch             -- fetchInstr_ok_facts
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv         -- s4_chain, userMid_stable, setupStable_*
import all IsaWitness.Std.Cycle.Proof.S3ReadyExec
import all IsaWitness.Std.Cycle.Proof.S3TakenQ               -- SysScope / PartTakenQ / PartTakenTerm bodies

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

-- `SysImpOut` / `SysScope` now live in S3TakenQ (l6-2, port db975ea, decision 109 D1); the non-terminal
-- `.sys op` clause of `PartTakenQ` is `SysScope op`, so `hS` is read from `hQ` below.

/-- `SCR_EL3.GCSEn = 0` at the decode-start state (the transport of the signed `gcsEnRes0`; no such lemma existed in
port or 75179cf). `FEAT_GCS = false` comes from `ExecFrame sX` (`noGcs_of_execFrame`) moved back to `s` along the
`FeatureImpl` equation of `reachExec_execInv`; `SCR_EL3` is setup-stable from `s` to `sX` (as in
`esbCallFacts_reachExec`, S3EsbWiring). -/
theorem gcsEn_zero_reachExec {inv : InventoryWitnesses} {s : IsaWitness.Std.State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (H : S3Hyp inv s c acc) {sF sX : IsaWitness.Std.State}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} (hReach : ReachExec s sF sX drawn w) :
    _get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get sX.regs) = 0#1 := by
  obtain ⟨hExecX, _, _, hFIX⟩ := reachExec_execInv H hReach
  have hG : featureAt s.regs .FEAT_GCS = false :=
    (featureAt_congr hFIX _).symm.trans (noGcs_of_execFrame hExecX.1.2.1)
  obtain ⟨s4, hRF, hFetch, hMid⟩ := hReach
  obtain ⟨_, _, _, _, _, _, _, _, _, hSCR4, _⟩ :=
    s4_chain inv s c acc H.toS3HypBase H.hnoReset s4 drawn hRF
  obtain ⟨_, _, hRegsF, hStepF, _⟩ :=
    fetchInstr_ok_facts inv s c acc H.toS3HypBase H.hnoReset H.noResidual H.hnoIllegal H.syncCfg H.nonSecure
      s4 drawn hRF (.__A64, w) sF hFetch
  have hSCR : Register.SCR_EL3.get sX.regs = Register.SCR_EL3.get s.regs :=
    ((userMid_stable setupStable_scrEl3 sF .__A64 w hStepF hMid).trans
      (by rw [hRegsF]; exact setupStable_scrEl3.fetch _ _)).trans hSCR4
  rw [hSCR]
  exact H.gcsEnRes0 hG

/-- `GapCtx` form of the transport. -/
theorem gcsEn_zero_of_gapCtx {W : Footprint} {sX : IsaWitness.Std.State} (hC : GapCtx W sX) :
    _get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get sX.regs) = 0#1 := by
  obtain ⟨_, _, _, _, _, _, _, H, hReach⟩ := hC.reach
  exact gcsEn_zero_reachExec H hReach

/-- The type of a generated SYS leaf `<OP>_SysOpsWrite_<hash> el op0 op1 CRn op2 CRm t`. -/
abbrev SysLeaf := BitVec 2 → BitVec 2 → BitVec 3 → BitVec 4 → BitVec 3 → BitVec 4 → Int → SailM Unit

/-- The 14 EL0 by-VA cache-maintenance leaves (`X_read t`, then `AArch64_DC` / `AArch64_IC__1` translating a user VA
with acctype DC / IC). Proved under the DC/IC translation contract (decisions 170, 194; `DcVa.dcByVa_sysLeafOK`). -/
def dcByVaLeaves : List SysLeaf :=
  [DC_CVAC_SysOpsWrite_a3e7839db596aa73, DC_CVADP_SysOpsWrite_2fe8e7b346963113,
   DC_CIVAC_SysOpsWrite_aa1291714e4724c8, DC_CVAP_SysOpsWrite_6979d303ac43aa55,
   IC_IVAU_SysOpsWrite_f40d5c6453a840a5, DC_CVAU_SysOpsWrite_994be56e554e4f7c,
   DC_CGVAC_SysOpsWrite_c31db9a0c232aa17, DC_CIGDVAC_SysOpsWrite_2ef9f271e7e2809f,
   DC_CGDVADP_SysOpsWrite_8e52ffae1d90dad3, DC_CGDVAC_SysOpsWrite_ec22b0e1f02114c3,
   DC_CGDVAP_SysOpsWrite_341059a5c0ebf49f, DC_CIGVAC_SysOpsWrite_8404661bd642a412,
   DC_CGVADP_SysOpsWrite_6e93030bf0a27352, DC_CGVAP_SysOpsWrite_884677eb0934135e]

/-- **DC GVA / DC GZVA encodings** (decision 195): `op0 = 01, op1 = 011, CRn = C7, CRm = C4, op2 = 011 / 100`.
Architecturally UNDEFINED without FEAT_MTE2, but the model dispatches them by encoding alone and zeroes tag memory
(`AArch64_MemZero _ CacheType_Tag`). `SysTagZeroOut` says a SYS call is neither. -/
@[expose] def SysTagZeroOut (op0 op1 crn crm op2 : Int) : Prop :=
  (((((integer_subrange crm 3 0 == 0b0100#4) && (integer_subrange crn 3 0 == 0b0111#4)) &&
    (integer_subrange op0 1 0 == 0b01#2)) && (integer_subrange op1 2 0 == 0b011#3)) &&
    (integer_subrange op2 2 0 == 0b011#3 || integer_subrange op2 2 0 == 0b100#3)) = false

/-- Decision 195 call scope: no `SYS` at the DC GVA / GZVA encodings (a model-fidelity defect, out of scope). -/
@[expose] def SysTagZeroScope : SysOp → Prop
  | .instr op0 op1 crn crm op2 _ => SysTagZeroOut op0 op1 crn crm op2
  | _ => True

theorem not_gva_of_out {op0 op1 crn crm op2 : Int} (h : SysTagZeroOut op0 op1 crn crm op2) :
    ¬ (((((integer_subrange crm 3 0 == 0b0100#4) && (integer_subrange crn 3 0 == 0b0111#4)) &&
      (integer_subrange op0 1 0 == 0b01#2)) && (integer_subrange op1 2 0 == 0b011#3)) &&
      (integer_subrange op2 2 0 == 0b011#3)) = true := by
  intro hc; simp only [Bool.and_eq_true] at hc; simp [SysTagZeroOut, hc] at h

theorem not_gzva_of_out {op0 op1 crn crm op2 : Int} (h : SysTagZeroOut op0 op1 crn crm op2) :
    ¬ (((((integer_subrange crm 3 0 == 0b0100#4) && (integer_subrange crn 3 0 == 0b0111#4)) &&
      (integer_subrange op0 1 0 == 0b01#2)) && (integer_subrange op1 2 0 == 0b011#3)) &&
      (integer_subrange op2 2 0 == 0b100#3)) = true := by
  intro hc; simp only [Bool.and_eq_true] at hc; simp [SysTagZeroOut, hc] at h

/-- A leaf runs in the gap's `RunOK2` shape from every strong state, for every in-range `t`. -/
def SysLeafOK (W : Footprint) (sX : IsaWitness.Std.State) (leaf : SysLeaf) : Prop :=
  ∀ (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int),
    (0 ≤ t ∧ t ≤ 31) → ∀ s, ExecInvW W sX s → RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX)
      (leaf el op0 op1 crn op2 crm t s)

/-- Gap 11. `SysScope` comes from `hQ` (db975ea); `SCR_EL3.GCSEn = 0` from `GapCtx` (ct-1 stage 2, 75179cf). -/
theorem sysCalls_gap {W : Footprint} {sX u : IsaWitness.Std.State} (op : SysOp) (hC : GapCtx W sX)
    (hNT : ¬ PartTakenTerm (Call.sys op)) (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u) (hQ : PartTakenQ u (.sys op))
    (hTZ : SysTagZeroScope op)
    -- The 14 by-VA DC / IC leaves (proved under the translation contract, decision 194) and DC ZVA (named, decision 195).
    (hDcByVa : ∀ leaf ∈ dcByVaLeaves, SysLeafOK W sX leaf)
    (hZva : SysLeafOK W sX DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.sys op).run u) := by
  have hg : _get_SCR_EL3_Type_GCSEn (sX.regs.bank_BitVec_64 Bank_BitVec_64.SCR_EL3) = 0#1 :=
    gcsEn_zero_of_gapCtx hC
  -- `PartTakenQ u (.sys op)` is `SysScope op` off the terminal `writePState` row (S3TakenQ db975ea).
  have hS : SysScope op := by
    cases op <;> first | exact absurd trivial hNT | exact hQ
  cases op with
  | accessCheck op0 op1 crn crm op2 rt dir =>
    -- DONE by existing lemma: S3UserSysReg.lean:47 `ps_checkSystemAccess` (no argument premise).
    exact runOK2_weaken_taken (fun _ => callTaken_of_done) (ps_iff.1 (ps_checkSystemAccess W sX op0 op1 crn crm op2 rt dir) u hI)
  | read128 op0 op1 crn crm op2 t t2 =>
    -- DONE given `himp`: S3SysUnalloc.lean:270 `SysOpsW.sysRegRead128_closed`.
    exact runOK2_weaken_taken (fun _ => callTaken_of_done) (ps_iff.1 (SysOpsW.sysRegRead128_closed hW ha64 op0 op1 crn crm op2 t t2 hS) u hI)
  | write128 op0 op1 crn crm op2 t t2 =>
    -- DONE given `himp`: S3SysUnalloc.lean:277 `SysOpsW.sysRegWrite128_closed`.
    exact runOK2_weaken_taken (fun _ => callTaken_of_done) (ps_iff.1 (SysOpsW.sysRegWrite128_closed hW ha64 op0 op1 crn crm op2 t t2 hS) u hI)
  | instr128 op0 op1 crn crm op2 t t2 =>
    -- DONE given `himp`: S3SysUnalloc.lean:284 `SysOpsW.sysInstr128_closed`.
    exact runOK2_weaken_taken (fun _ => callTaken_of_done) (ps_iff.1 (SysOpsW.sysInstr128_closed hW ha64 op0 op1 crn crm op2 t t2 hS) u hI)
  | instr op0 op1 crn crm op2 t =>
    obtain ⟨h01, ht, himp⟩ := hS
    -- S3SysOpsWCall.lean:433 `SysOpsW.sysInstr_call` (GCSSS1 / GCSPUSHM closed inside via `hg`; 197 trap/undef
    -- branches closed in S3SysOpsWT1a..d). Its 21 per-operation premises: 4 RCTX closed, 14 from `hDcByVa`, ZVA from `hZva`,
    -- GVA / GZVA absurd at their encodings under `hTZ` (decision 195).
    have V : ∀ leaf ∈ dcByVaLeaves, ∀ el, ∀ s, ExecInvW W sX s → RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX)
        (leaf el (integer_subrange op0 1 0) (integer_subrange op1 2 0) (integer_subrange crn 3 0)
          (integer_subrange op2 2 0) (integer_subrange crm 3 0) t s) :=
      fun leaf hl el => hDcByVa leaf hl el _ _ _ _ _ t ht
    exact SysOpsW.sysInstr_call hW ha64 hg op0 op1 crn crm op2 t ht h01 himp
      (fun el => SysOpsW.opsWe.cfpRctx hW ha64 el _ _ _ _ _ t ht)    -- S3RctxRestrict.lean:249
      (fun el => SysOpsW.opsWe.dvpRctx hW ha64 el _ _ _ _ _ t ht)    -- S3RctxRestrict.lean:259
      (fun el => SysOpsW.opsWe.cppRctx hW ha64 el _ _ _ _ _ t ht)    -- S3RctxRestrict.lean:269
      (V _ (by simp [dcByVaLeaves]))                                  -- CVAC
      (fun el => SysOpsW.opsWe.cospRctx hW ha64 el _ _ _ _ _ t ht)   -- S3RctxRestrict.lean:279
      (V _ (by simp [dcByVaLeaves])) (V _ (by simp [dcByVaLeaves])) (V _ (by simp [dcByVaLeaves]))  -- CVADP CIVAC CVAP
      (fun el => hZva el _ _ _ _ _ t ht)                              -- ZVA
      (V _ (by simp [dcByVaLeaves])) (V _ (by simp [dcByVaLeaves]))  -- IVAU CVAU
      (V _ (by simp [dcByVaLeaves])) (V _ (by simp [dcByVaLeaves])) (V _ (by simp [dcByVaLeaves]))
      (V _ (by simp [dcByVaLeaves]))                                  -- CGVAC CIGDVAC CGDVADP CGDVAC
      (fun h => absurd h (not_gva_of_out hTZ))                        -- GVA (decision 195 scope)
      (V _ (by simp [dcByVaLeaves])) (V _ (by simp [dcByVaLeaves])) (V _ (by simp [dcByVaLeaves]))
      (V _ (by simp [dcByVaLeaves]))                                  -- CGDVAP CIGVAC CGVADP CGVAP
      (fun h => absurd h (not_gzva_of_out hTZ))                       -- GZVA (decision 195 scope)
      u hI
  | instrR op0 op1 crn crm op2 t =>
    obtain ⟨_, _, himp⟩ := hS
    -- G-C: af2/s3/S3SysGcsSysl.lean (GCSSS2 / GCSPOPM end under `hg`, else `unallocAny_ps`).
    exact SysOpsW.sysInstrR_call hW ha64 hg op0 op1 crn crm op2 t himp u hI
  | writePState _ _ => exact absurd trivial hNT
  | read _ _ _ _ _ _ => exact absurd trivial hNT
  | write _ _ _ _ _ _ => exact absurd trivial hNT

/-! Assembly: `s3_partTaken_final_scoped` passes `hTZ` from `CallScopeQ` (decision 195), `hDcByVa` from
  `DcVa.dcByVa_sysLeafOK` under `DcTranslateRes`, and `hZva` from `DcZeroRes`. -/

end

end IsaWitness.Std.Cycle.Proof
