/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Vocab
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.Cycle.Interface.S3.Calls
public import IsaWitness.Cycle.Interface.S3.Scope
public import IsaWitness.Cycle.Interface.S3.Hyp
public import IsaWitness.Cycle.Interface.S3.V2
public import IsaWitness.Arch.Interface.Facts
public import IsaWitness.Arch.Interface.Exception.Iesb
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.RestoreCompose

/-!
# Census definitions ([F], additive; D739 stream C, lane-c; D793 V2Census)

Definitions only: the verbatim v10 def closure of `PartTakenInventoryCensus2`, `CensusEncQV2`
and `CensusQ`, each block marked with its v10 source. One edit: `ProgSetsSatI.setRegs` follows
the rewrite `Prog.setRegs g fp k` (frames moved to `Prog.FramesOK`, D623 e).
-/

set_option autoImplicit false
@[expose] public section

namespace IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model

-- source: Std/UserView/Agreement/Internal/RegimeAgreement.lean
def regimeReads : List Loc :=
  [.field .FeatureImpl, .bBitVec_32 .SCR, .bBitVec_64 .SCR_EL3, .bBitVec_64 .HCR_EL2,
    .pstate .EL, .pstate .nRW]

end IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.S3Narrow
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb

-- source: Cycle/Proof/S3Narrow/Defs.lean
def branchReads : List Loc :=
  regimeReads ++
    [.bBitVec_64 .BRBFCR_EL1, .bBitVec_64 .MDCR_EL3, .bBitVec_64 .BRBCR_EL1,
     .bBitVec_64 .BRBCR_EL2, .bBitVec_64 .TCR_EL1, .bBitVec_64 .TCR_EL2, .bBitVec_64 .TCR_EL3,
     .bBitVec_64 .MDCR_EL2, .bBitVec_64 .PMBLIMITR_EL1, .bBitVec_64 .PMBSR_EL1,
     .bBitVec_64 .PMSCR_EL1, .bBitVec_64 .PMSCR_EL2,
     .bBitVec_64 .SPESamplePreviousBranchAddress,
     .bBool .SPESamplePreviousBranchAddressValid,
     .bVector_BitVec_64_32 .SPESampleAddress,
     .bVector_Bool_32 .SPESampleAddressValid,
     .bBitVec_64 .PMSIDR_EL1,
     .bBool .SPESampleInFlight]

end IsaWitness.Std.Cycle.Proof.S3Narrow

namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb

-- source: Cycle/Proof/S3Exact/Defs.lean
/-- The locations of the `ReadyRegsEq` registers. -/
def readyEqLocs : List Loc :=
  [.bBitVec_32 ._EDSCR, .bBitVec_64 .MDCCSR_EL0, .bBitVec_64 .OSECCR_EL1, .bBitVec_32 .EDECR,
   .bBitVec_64 .MDSCR_EL1, .bBool .SPESampleInFlight, .pstate .EL, .pstate .nRW,
       .field .FeatureImpl,
   .bBitVec_64 .SCR_EL3, .bInt .NUM_PMU_COUNTERS, .field .«__emulator_termination_opcode»,
       .bBitVec_32 .EDESR]

-- source: Cycle/Proof/S3Exact/Defs.lean
/-- The per-update readiness condition for `prog_runOK_sat`: no overlap with readiness reads
    other than
`Branchtypetaken`, which, if written, is written off RESET. -/
def ReadySet (g : State → Regs → Regs) (fp : Footprint) : Prop :=
  (∀ k ∈ S3Narrow.branchReads ++ readyEqLocs, ∀ l' ∈ fp, LocAlg.overlap k l' = false) ∧
    ∀ s r, BttNotReset r → BttNotReset (g s r)

-- source: Cycle/Kit/Frame/Defs/ExecFrame.lean
/-- Everything `ExecFrame` reads. -/
def execFrameLocs : List Loc :=
  [.field .FeatureImpl, .field .«__ThisInstrEnc», .bInt .__max_implemented_sveveclen,
   .bInt .__max_implemented_smeveclen]

-- source: Cycle/Kit/Step/Defs/RunOK2.lean
/-- What `KernelMaintainedCfg` reads. -/
def kmcLocs : List Loc :=
  [.bBitVec_32 ._EDSCR, .bBitVec_32 .EDESR, .bBitVec_32 ._EDECCR, .bBitVec_64 .OSECCR_EL1,
      .bBitVec_32 .EDECR,
   .bBitVec_64 .MDSCR_EL1, .bBitVec_64 .PMBLIMITR_EL1, .bBitVec_64 .PMSCR_EL1,
       .bBitVec_64 .PMSCR_EL2,
   .bBool .SPESampleInFlight, .bBitVec_64 .BRBCR_EL1, .bBitVec_64 .BRBCR_EL2,
   .bBitVec_64 .MAIR_EL1, .bBitVec_64 .MAIR_EL2, .bBitVec_64 .MAIR_EL3, .field .FeatureImpl,
   -- `EL0E0pd1` (decision 178a): ELIsInHost(EL0)'s registers and the two TCRs
   .bBitVec_64 .SCR_EL3, .bBitVec_64 .HCR_EL2, .bBitVec_64 .TCR_EL1, .bBitVec_64 .TCR_EL2,
       .bBitVec_32 .SCR]

-- source: Cycle/Proof/S3CensusFp.lean
/-- A branch-bookkeeping register update: it keeps cycle readiness (`ReadySet`) and avoids the
    frame,
kernel-maintained, translation-control and `ShouldAdvanceIT` locations. -/
@[expose] def BranchSetOK (g : State → Regs → Regs) (fp : Footprint) : Prop :=
  ReadySet g fp ∧ (∀ k ∈ execFrameLocs, ∀ l ∈ fp, UserView.LocAlg.overlap k l = false) ∧
  (∀ k ∈ kmcLocs, ∀ l ∈ fp, UserView.LocAlg.overlap k l = false) ∧
  (∀ k ∈ ArchFacts.translationControlLocs, ∀ l ∈ fp, UserView.LocAlg.overlap k l = false) ∧
  (∀ l ∈ fp, UserView.LocAlg.overlap (.field .ShouldAdvanceIT) l = false)

-- source: Cycle/Proof/S3Exact/Defs.lean
/-- The non-GPR/Z data locations of (c): every location any of the 661 walked witnesses writes,
    outside the
branch registers (walker census, ct-1 scratch walk1.tsv),
    plus the EL0-writable system state written by the system
forms (rows 5-8), the exclusive-monitor and wait state (ct-1),
    and the registers written by EL0 `MSR SCXTNUM_EL0` /
`MSR DBGDTRTX_EL0` (decision 184). -/
def censusDataLocs : List Loc :=
  [.bInt .SEE, .bBitVec_8 .SPESampleSubclass, .bBitVec_2 .SPESampleClass,
      .bBool .SPESampleSubclassValid,
   .field .SP_EL0, .field .FPSR, .nzcv, .bBitVec_64 .SPESampleEvents, .field .SPESampleOpType,
   .bBitVec_64 .GCSPR_EL0, .field .BTypeCompatible,
   -- EL0-writable system state (sys forms, rows 5-8): PSTATE masks and controls (entry reads,
   -- so T-mode only)
   .pstate .D, .pstate .A, .pstate .I, .pstate .F, .pstate .DIT, .pstate .SSBS, .pstate .TCO,
   .field .FPCR, .bBitVec_64 .TPIDR_EL0, .bBitVec_64 .TPIDR2_EL0,
   .bBitVec_64 .PMCR_EL0, .bBitVec_64 .PMSELR_EL0, .bBitVec_64 .PMCCNTR_EL0,
       .bBitVec_64 .PMCNTENSET_EL0,
   .bBitVec_64 .PMOVSCLR_EL0, .bBitVec_64 .PMCCFILTR_EL0, .bBitVec_64 .PMSWINC_EL0,
       .bBitVec_64 .PMXEVCNTR_EL0,
   .bVector_BitVec_64_32 .PMEVCNTR_EL0, .bBitVec_64 .CNTV_CTL_EL0, .bBitVec_64 .CNTV_CVAL_EL0,
   .bBitVec_64 .CNTP_CTL_EL0, .bBitVec_64 .CNTP_CVAL_EL0, .bInt .__clock_divider,
       .bInt .__last_cycle_count,
   -- exclusive monitor and wait state (ct-1)
   .bBool .__ExclusiveMonitorSet, .bBitVec_1 .EventRegister, .bBool .IsWFEsleep, .bBool .IsWFIsleep,
   .bBitVec_32 ._DormantCtlReg, .field .RC,
   -- EL0 MSR targets (decision 184, cleanup 3.3)
   .bBitVec_64 .SCXTNUM_EL0, .bBitVec_64 .DBGDTRTX_EL0,
   -- EL0 CNTP_* / CNTV_* under VHE redirection write the EL2 timers (decision 209)
   .bBitVec_64 .CNTHP_CTL_EL2, .bBitVec_64 .CNTHP_CVAL_EL2, .bBitVec_64 .CNTHV_CTL_EL2,
       .bBitVec_64 .CNTHV_CVAL_EL2,
   .bBitVec_64 .CNTHPS_CTL_EL2, .bBitVec_64 .CNTHPS_CVAL_EL2, .bBitVec_64 .CNTHVS_CTL_EL2,
       .bBitVec_64 .CNTHVS_CVAL_EL2]

-- source: Cycle/Proof/S3Exact/Defs.lean
/-- The uniform data write list for (c): every GPR and Z register,
    plus the census data locations. -/
def s3DataLocs : List Loc :=
  (List.finRange 31).map Loc.gpr ++ (List.finRange 32).map Loc.z ++ censusDataLocs

-- source: Cycle/Proof/S3CensusFp.lean
/-- A census register update: inside the census footprint `W`,
    and data-only or branch bookkeeping. -/
@[expose] def CensusSet (W : Footprint) (g : State → Regs → Regs) (fp : Footprint) : Prop :=
  (∀ l ∈ fp, l ∈ W) ∧ ((∀ l ∈ fp, l ∈ s3DataLocs) ∨ BranchSetOK g fp)

-- source: Cycle/Kit/RunOutcome/Defs/ProgRun.lean
inductive ProgSetsSatI (P : (State → Regs → Regs) → Footprint → Prop) : Prog → Prop where
  | done : ProgSetsSatI P .done
  | setRegs {g fp k} : P g fp → ProgSetsSatI P k → ProgSetsSatI P (.setRegs g fp k)
  | bump {site k} : ProgSetsSatI P k → ProgSetsSatI P (.bump site k)
  | skip {ks k} : ProgSetsSatI P k → ProgSetsSatI P (.skip ks k)
  | peek {α} {f : Regs → α} {k} : (∀ v, ProgSetsSatI P (k v)) → ProgSetsSatI P (.peek f k)
  | choose {α site} {u : Undef α} {k} : (∀ v, ProgSetsSatI P (k v)) →
      ProgSetsSatI P (.choose site u k)
  | test {c t e} : ProgSetsSatI P t → ProgSetsSatI P e → ProgSetsSatI P (.test c t e)
  | call {α} {c : State → Call α} {k} : (∀ v, ProgSetsSatI P (k v)) → ProgSetsSatI P (.call c k)
  | raise {e} : ProgSetsSatI P (.raise e)

-- source: Cycle/Kit/RunOutcome/Defs/ProgRun.lean
/-- Every register update of the program satisfies `P` (a value-aware `Prog.Writes`);
    introduction rules
`ProgSetsSat.done` … `ProgSetsSat.raise`. -/
def ProgSetsSat (P : (State → Regs → Regs) → Footprint → Prop) (p : Prog) : Prop := ProgSetsSatI P p

end IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Std.Cycle.Proof.S3CensusFpCore
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb

-- source: Cycle/Proof/S3CensusFpCore.lean
/-- The register footprint of an entry at `el`, sub-effects included. -/
@[expose] def entryFp (el : BitVec 2) : Footprint :=
  entryFootprint el (entrySub.sve ++ entrySub.brbe ++ entrySub.spe)

-- source: Cycle/Proof/S3CensusFpCore.lean
/-- The part of a census footprint that entry does not already restore. -/
@[expose] def dedupFp (el : BitVec 2) (W : Footprint) : Footprint :=
  W.filter (fun l => decide (l ∉ entryFp el))

-- source: Cycle/Proof/S3CensusFpCore.lean
/-- **Census footprint condition, entry overlap allowed.** -/
@[expose] def WriteFpOKDedup (W : Footprint) : Prop :=
  ∀ el : BitVec 2, el = 1#2 ∨ el = 2#2 →
    (entryFp el ++ dedupFp el W).Pairwise Disj ∧ (entryFp el ++ dedupFp el W).Nodup

end IsaWitness.Std.Cycle.Proof.S3CensusFpCore

namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb

-- source: Cycle/Proof/S3CensusFp.lean
/-- The locations a form's calls may write (decision 112): data locations, and `profAmbient`
(`= CycleAmbient.tail`), which a mid-program `.profile` call writes. -/
@[expose] def censusCallLocs : List Loc := s3DataLocs ++ CycleAmbient.tail

-- source: Cycle/Proof/S3CensusFp.lean
/-- The branch bookkeeping branch programs write besides data: PC, branch type,
    branch-taken flag. -/
@[expose] def branchLocs : List Loc := [.field ._PC, .field .Branchtypetaken,
    .field .«__BranchTaken», .field .BTypeNext]

-- source: Cycle/Proof/S3CensusFp.lean
/-- The locations a census program may write: data and branch bookkeeping. -/
@[expose] def censusLocs : List Loc := s3DataLocs ++ branchLocs

-- source: Cycle/Proof/S3CensusFp.lean
/-- A form's census writes: its declared writes that are census locations. -/
@[expose] def censusWrites {f : Form} (w : FormWitness f) : List Loc :=
  w.effects.writes.filter (fun l => decide (l ∈ censusLocs))

-- source: Cycle/Proof/S3CensusFp.lean
/-- A form's census writes that are not already call writes (decision 112: a `.profile` call's
    `profAmbient` can
repeat declared SPE / PMU writes, so they are dropped here to keep the footprint duplicate-free). -/
@[expose] def censusWritesNC {f : Form} (w : FormWitness f) : List Loc :=
  (censusWrites w).filter (fun l => decide (l ∉ callWrites w.effects.calls))

-- source: Cycle/Proof/S3CensusFp.lean
/-- **The census footprint** of a form: `execWritesFp (censusWritesNC w ++ callWrites
    w.effects.calls)`, the
`GapCtx.foot` shape. -/
@[expose] def censusWritesFp {f : Form} (w : FormWitness f) : Footprint :=
  (censusWritesNC w ++ callWrites w.effects.calls).insert (.bInt .SEE)

-- source: Cycle/Proof/S3CensusFp.lean
/-- **Census fields 1–3** (replacing `PartTakenCensusOK`'s write-footprint fields): every
    register update of every
case program is a census update into `censusWritesFp w`; the call writes are data locations; and
    the footprint is
entry-compatible (`WriteFpOKDedup`), pairwise disjoint and duplicate-free. -/
@[expose] def CensusFpOK {f : Form} (w : FormWitness f) : Prop :=
  (∀ (real : Type) [SailReal real] [SailReal.Laws real] (cs : Case w.spec.Fields),
      cs ∈ w.spec.cases →
    ∀ fields, ProgSetsSat (CensusSet (censusWritesFp w)) (cs.prog real fields)) ∧
  (∀ l ∈ callWrites w.effects.calls, l ∈ censusCallLocs) ∧
  S3CensusFpCore.WriteFpOKDedup (censusWritesFp w) ∧ (censusWritesFp w).Pairwise Exception.Disj ∧
  (censusWritesFp w).Nodup

-- source: Cycle/Proof/S3PartTakenCensus.lean
/-- **Per-witness census (fields 1–3 reshaped)**: `CensusFpOK` (census register updates into the
    census footprint,
call writes are data, the footprint is entry-compatible in the deduplicated sense,
    pairwise disjoint, duplicate-free),
then `PartTakenCensusOK`'s fields 4–7 unchanged. -/
@[expose] def PartTakenCensusOK2 (Q : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop)
    {f : Form} (w : FormWitness f) : Prop :=
  CensusFpOK w ∧
  (∀ (real : Type) [SailReal real] [SailReal.Laws real]
    (cs : Case w.spec.Fields), cs ∈ w.spec.cases → ∀ fields,
      (cs.prog real fields).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) ∧
  (∀ (real : Type) [SailReal real] [SailReal.Laws real]
    (cs : Case w.spec.Fields), cs ∈ w.spec.cases → ∀ fields,
      (cs.prog real fields).Raises [.undefined, .see, .exceptionTaken, .unpredictable]) ∧
  (∀ (real : Type) [SailReal real] [SailReal.Laws real]
    (cs : Case w.spec.Fields), cs ∈ w.spec.cases → ∀ fields,
      (cs.prog real fields).CallArgs Q (fun _ => True)) ∧
  (∀ k, k ∈ ([CallKind.load64B, .store64B, .store64BRet] : List CallKind) →
    k ∈ w.effects.calls → f ∈ ls64Forms)

-- source: Cycle/Proof/S3PartTakenCensus.lean
/-- Inventory-wide census obligations (`PartTakenCensusOK2`). -/
@[expose] def PartTakenInventoryCensus2 (Q : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop)
    (inv : InventoryWitnesses) : Prop :=
  ∀ f (w : FormWitness f), inv f = some w → PartTakenCensusOK2 Q w

-- source: Cycle/Proof/S3SysRegDispatchV2.lean
/-- The decoder's field ranges of a system-register encoding (`op0` 2 bits, `op1` 3, `CRn` 4,
    `CRm` 4, `op2` 3): the forms
pass `UInt` of bit slices. Premise of `SysRegDispatchOKV2` so that `integer_subrange` guards
    cannot alias (pipeline / ct-1:
`CRm = 24` reads as the `PMEVTYPER` block). -/
def EncRange (op0 op1 crn crm op2 : Int) : Prop :=
  (0 ≤ op0 ∧ op0 ≤ 3) ∧ (0 ≤ op1 ∧ op1 ≤ 7) ∧ (0 ≤ crn ∧ crn ≤ 15) ∧ (0 ≤ crm ∧ crm ≤ 15) ∧
      (0 ≤ op2 ∧ op2 ≤ 7)

-- source: Cycle/Proof/S3W11EncQ.lean
/-- The decoded field ranges at an `MRS` / `MSR` call (a census call-argument fact). -/
@[expose] def EncQ : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop
  | _, _, .sys (.read op0 op1 crn crm op2 _) => EncRange op0 op1 crn crm op2
  | _, _, .sys (.write op0 op1 crn crm op2 _) => EncRange op0 op1 crn crm op2
  | _, _, _ => True

-- source: Cycle/Proof/S3CensusDefectScope.lean
/-- A call outside the census exclusions: not a modelled model defect (decision 167),
    and not an IMPDEF system
instruction (decision 173). -/
@[expose] public def NoDefectQ : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop
  | _, _, .defect _ => False
  | _, _, .sys op => SysImpScope op
  | _, _, _ => True

-- source: Cycle/Proof/S3WriteV2.lean
/-- Common tail of the proposed single-write clauses. The pair-write clause stays unchanged. -/
def WriteFlagsV2 (a : AccessDescriptor) : Prop :=
  a.nonfault = false ∧ a.firstfault = false ∧ a.ls64 = false ∧ a.tagaccess = false ∧
      a.a32lsmd = false ∧
  a.write = true ∧ a.read = false ∧ a.atomicop = false ∧ a.rcw = false ∧
  (a.exclusive = true → a.acctype = .AccessType_GPR) ∧
  ((a.acqsc || a.acqpc || a.relsc) = true → a.acctype = .AccessType_GPR ∨ SimdRelease a)

-- source: Cycle/Proof/S3WriteV2.lean
/-- Instantiate with the call state's current EL, security0 and tmeFlag. -/
def WriteArgsV2 (el : BitVec 2) (ss : SecurityState) (tx : Bool) (n : Nat) (a : AccessDescriptor)
    : Prop :=
  (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
  (a.el = el ∨ a.el = EL0) ∧ (a.ss = ss ∨ a.ss = .SS_NonSecure) ∧
  (a.acctype = .AccessType_GPR ∨ a.acctype = .AccessType_ASIMD) ∧
  (a.transactional = tx ∨ a.transactional = false) ∧ WriteFlagsV2 a

-- source: Cycle/Proof/S3WithWriteV2.lean
/-- Override exactly the ordinary write clause. Parameterizing the input predicate
keeps the definition independent of the dispatcher and its proof modules. -/
def WithWriteV2 (Q : ∀ {α : Type}, State → Call α → Prop)
    (security : Regs → SecurityState) (tx : Regs → Bool) :
    ∀ {α : Type}, State → Call α → Prop
  | _, u, .mem (.write _ n a _) => WriteArgsV2 u.regs.PSTATE.EL (security u.regs) (tx u.regs) n a
  | _, u, c => Q u c

-- source: Cycle/Proof/S3PartTakenScopedCfgWDefs.lean
/-- The land census condition on the V2 write gap. -/
@[expose] def CensusEncQV2 {α : Type} (u : IsaWitness.Std.State) (c : Call α) : Prop :=
  (NoDefectQ u c → WithWriteV2 @PartTakenQ Mem.security0 Mem.tmeFlag u c) ∧ EncQ u c

-- source: Cycle/Proof/S3CensusDefectScope.lean
/-- The census call condition: `PartTakenQ` at every call that is not a modelled model defect. -/
@[expose] public def CensusQ {α : Type} (u : IsaWitness.Std.State) (c : Call α) : Prop :=
  NoDefectQ u c → PartTakenQ u c

end IsaWitness.Std.Cycle.Proof

end
