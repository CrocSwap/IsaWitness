/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.ModelIface.Step.Kit.UserView
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-!
# Liftability of a form to the user view

`liftable P S E` decides whether the generic projection theorem applies to the form specification
    `S` with
effects `E` (v2.3.1 `FormEffects`): every location a program reads is a user-view location, a
    location named by
one of `S`'s context atoms, or a configuration location of the profile `P`; every location it writes
    is a
user-view location or a kept location of `P`; every call has a kind `P` allows. It is a `Bool` over
    the lists
`S.reads`, `E.writes` and `E.calls`, so the gate computes it per form. `liftable_sound` turns `=
    true` into the
program facts (`Prog.Reads`, `Prog.Writes`, `Prog.Calls`) over the named lists.

Calls: `liftable` checks only that each call's kind is allowed. A call's register effect is not in
    `E.writes`; it is
the call interpretation's obligation (`Interp.call` in `ProjStep`: congruence on agreeing states),
    not a
`CallFootprint`. The schema's remark that a form whose calls lack a `CallFootprint` "is not
    liftable" refers to a
footprint-based notion; this one discharges calls through the interpretation instead.

Clause 4 (residuals) is the ledger's residual classification. Clause 5 (exceptions) is the profile's
    allowed
exception call kinds: each one an entry the L1 exception library consumes.

`v1Profile` is the profile proposed from the liftability run over the ledger's 154 proved and
    residual forms
(2026-12-04). It names every non-user location those forms touch; see its docstring for each class.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView
open IsaWitness.Std
set_option autoImplicit false

/-! ## Location classes -/

/-- The register locations `projRegs` reads: GPRs, NZCV, `SP_EL0`, `_PC`, `PSTATE.EL`, the saved
    return state
`ELR_EL1-3` / `SPSR_EL1-3` (read when `EL ≠ 0`), the `Z` registers
    (the view keeps their low 128 bits), `FPCR`,
`FPSR`, `TPIDR_EL0`, `TPIDRRO_EL0`. -/
@[expose] def userLocs : List Loc :=
  (List.finRange 31).map Loc.gpr ++ (List.finRange 32).map Loc.z ++
  [.nzcv, .field .SP_EL0, .field .«_PC», .pstate .EL, .field .FPCR, .field .FPSR,
   .bBitVec_64 .TPIDR_EL0, .bBitVec_64 .TPIDRRO_EL0,
   .bBitVec_64 .ELR_EL1, .bBitVec_64 .ELR_EL2, .bBitVec_64 .ELR_EL3,
   .bBitVec_64 .SPSR_EL1, .bBitVec_64 .SPSR_EL2, .bBitVec_64 .SPSR_EL3]

/-- The location a context atom reads, if it names one. `signal` atoms are vocabulary only (v2.4)
    and name none.
These locations only ENLARGE the set two runs must agree on
    (`readClass ⊆ V` in `liftable_projStep`); nothing here
claims a location is fixed. Showing that the two states agree on `V` is the consumer's obligation.
    -/
@[expose] def Atom.loc? : Atom → Option Loc
  | .feature _ _ => some (.field .FeatureImpl)
  | .variant _ _ => some (.field .VariantImplemented)
  | .pstate f _ => some (.pstate f)
  | .sys64 k _ _ _ => some (.bBitVec_64 k)
  | .sys32 k _ _ _ => some (.bBitVec_32 k)
  | .sys128 k _ _ _ => some (.bBitVec_128 k)
  | .sysBool k _ => some (.bBool k)
  | .sysInt k _ => some (.bInt k)
  | .signal _ _ => none

/-- Locations named by the form's context atoms (union over cases: an over-approximation, which only
    strengthens
the agreement premise). -/
@[expose] def ctxLocs {form : Form}
    (S : FormSpec form) : List Loc := S.cases.flatMap fun c => c.ctx.filterMap Atom.loc?

/-- A liftability profile: the configuration locations (fixed by the deployment profile or by an
    "off" frame),
the kept locations (non-user state a form may write: cycle-internal, or covered by a frame or an L4
                    contract),
and the allowed call kinds. -/
structure LiftProfile where
  config : List Loc
  kept : List Loc
  calls : List CallKind

/-- The read class of `S` under `P`. -/
@[expose] def readClass (P : LiftProfile) {form : Form}
    (S : FormSpec form) : List Loc := userLocs ++ ctxLocs S ++ P.config

/-- The write class under `P`. -/
@[expose] def writeClass (P : LiftProfile) : List Loc := userLocs ++ P.kept

/-- **Liftable**, decidable from the specification's lists. -/
@[expose] def liftable (P : LiftProfile) {form : Form} (S : FormSpec form)
    (E : FormEffects S) : Bool :=
  S.reads.all (· ∈ readClass P S) && E.writes.all (· ∈ writeClass P) && E.calls.all (· ∈ P.calls)

/-- The findings: reads, writes and calls outside the profile's classes. -/
def liftFindings (P : LiftProfile) {form : Form} (S : FormSpec form) (E : FormEffects S) :
    List Loc × List Loc × List CallKind :=
  (S.reads.filter (· ∉ readClass P S), E.writes.filter (· ∉ writeClass P), E.calls.filter
   (· ∉ P.calls))

/-- The reads outside the read class (computable from the specification alone, before effects are
    supplied). -/
def readsOutside (P : LiftProfile) {form : Form} (S : FormSpec form) : List Loc :=
  S.reads.filter (· ∉ readClass P S)

/-! ## Soundness -/

/-- What `liftable` delivers: every case program of `S` reads only the read class, writes only the
    write class
and makes only the profile's calls. -/
structure Lifts (P : LiftProfile) {form : Form} (S : FormSpec form) : Prop where
  reads : ∀ c ∈ S.cases, ∀ (real : Type) [SailReal real] (x : S.Fields), (c.prog real x).Reads
      (readClass P S)
  writes : ∀ c ∈ S.cases, ∀ (real : Type) [SailReal real] (x : S.Fields), (c.prog real x).Writes
      (writeClass P)
  calls : ∀ c ∈ S.cases, ∀ (real : Type) [SailReal real] (x : S.Fields), (c.prog real x).Calls
      P.calls

/-! ## The v1 profile (proposed) -/

/-- Debug halting state read by every form's readiness check: discharged by the debug-off frame. -/
@[expose] def debugLocs : List Loc := [.bBitVec_32 ._EDSCR, .bBitVec_64 .MDCCSR_EL0]

/-- BTI state read by every form (branch-target check). `PSTATE.BTYPE` and the page's guarded
    attribute are
finding F3: proposed for the user view (BTYPE in `projRegs`, the guarded bit in the fetch view);
    until then they
are named here. -/
@[expose] def btiLocs : List Loc := [.pstate .BTYPE, .bBool .InGuardedPage, .field .BTypeCompatible]

/-- SIMD and FP access control read by the SIMD forms (trap selection): fixed by the deployment
    profile. -/
@[expose] def simdAccessLocs : List Loc :=
  [.bBitVec_64 .CPACR_EL1, .bBitVec_64 .CPTR_EL2, .bBitVec_64 .CPTR_EL3, .bBitVec_64 .HCR_EL2,
   .bBitVec_64 .SCR_EL3, .bBitVec_64 .SMCR_EL1, .bBitVec_64 .SMCR_EL2, .bBitVec_64 .SMCR_EL3,
   .bBitVec_64 .ZCR_EL1, .bBitVec_64 .ZCR_EL2, .bBitVec_64 .ZCR_EL3, .pstate .SM, .pstate .nRW,
   .bInt .__max_implemented_smeveclen, .bInt .__max_implemented_sveveclen]

/-- Statistical-profiling sample state (read and written by the conditional-select family):
    discharged by the
SPE-off frame. -/
@[expose] def speLocs : List Loc :=
  [.bBool .SPESampleInFlight, .bBitVec_64 .SPESampleEvents, .bBitVec_8 .SPESampleSubclass,
   .bBitVec_2 .SPESampleClass, .field .SPESampleOpType]

/-- Memory-access controls read by the load/store forms (v1.1; one named discharge each, none
    assumed here):
* `SCTLR_EL1`, `SCTLR_EL2`: the EL0 SP alignment check reads the signed host bank,
  `IsaWitness.Chip.GB10.gb10_vhe_spBad` (`vheSctlrMask`).
* The MPAM banks: the access descriptor's PARTID/PMG are the NonSecure defaults on the VHE host,
  `IsaWitness.Chip.GB10.gb10_vhe_default_mpam` (`DefaultMpamDataSelectors`; `gb10_mpam_features`).
* `TSTATE`: no FEAT_TME on GB10, so the transactional state is never consulted,
  `IsaWitness.Chip.GB10.gb10_no_tme` / `gb10_tmeFlag_off`.
* `PSTATE.SP`: EL0t, `IsaWitness.Chip.GB10.pstateSp_of_el0t` / `agree_of_el0t_sp`. -/
@[expose] def memLocs : List Loc :=
  [.bBitVec_64 .SCTLR_EL1, .bBitVec_64 .SCTLR_EL2,
   .bBitVec_64 .MPAM0_EL1, .bBitVec_64 ._MPAM1_EL1, .bBitVec_64 .MPAM2_EL2, .bBitVec_64 ._MPAM3_EL3,
   .bBitVec_64 .MPAMSM_EL1, .bBitVec_64 .MPAMIDR_EL1, .bBitVec_64 .MPAMHCR_EL2, .bBitVec_64
       .MPAMVPMV_EL2,
   .bBitVec_64 .MPAMVPM0_EL2, .bBitVec_64 .MPAMVPM1_EL2, .bBitVec_64 .MPAMVPM2_EL2, .bBitVec_64
       .MPAMVPM3_EL2,
   .bBitVec_64 .MPAMVPM4_EL2, .bBitVec_64 .MPAMVPM5_EL2, .bBitVec_64 .MPAMVPM6_EL2, .bBitVec_64
       .MPAMVPM7_EL2,
   .field .TSTATE, .pstate .SP]

/-- SPE sample state written by the load/store sample (`SPESampleGeneralPurposeLoadStore` sets the
    subclass-valid
flag): part of `CycleAmbient` (Schema v2.4), kept by the debug/profiling-off frame
(`Debug.OffStmt.Quiet`). -/
@[expose] def speWriteLocs : List Loc := [.bBool .SPESampleSubclassValid]

/-- Cycle-internal branch state covered by the cycle-factorization obligation. -/
@[expose] def cycleLocs : List Loc :=
  [.bInt .SEE, .field .BTypeCompatible, .field .BTypeNext, .field .Branchtypetaken,
   .field .__BranchTaken]

/-- Translation controls used to form branch addresses. The deployment profile fixes the active
    bank. -/
@[expose] def tcrLocs : List Loc := [.bBitVec_64 .TCR_EL1, .bBitVec_64 .TCR_EL2]

/-- Guarded Control Stack controls and pointer. The GCS-off premise discharges their effects
on GB10 through `IsaWitness.Chip.GB10.gb10_no_gcs`. -/
@[expose] def gcsLocs : List Loc :=
  [.bBitVec_64 .GCSCRE0_EL1, .bBitVec_64 .HCRX_EL2, .bBitVec_64 .GCSPR_EL0]

/-- Calls lifted through the Translate view, exception library, quiet profiling and GCS-off
obligations, or the typed PAC call. The PAC call's readiness includes `PacTxSZWellFormed`. The
    FEAT_LS64
memory calls (`load64B`, `store64B`, `store64BRet`) lift like `read`/`write`: their write-frames are
`Memory/LS64Footprints`, their successful runs keep `readCfg`
    (`LdstKit.memLoad64B_readCfg`, `memStore64B_readCfg`).
The v1 interpretation uses a sequential RMW for `atomic`, an explicit choice for `exclusivePass`,
    framed monitor
state for `setExclusive`, and an exception outcome for `alignmentAbort`. `userSys`
    (EL0 system operations: MRS / MSR of the
six EL0 registers, keyed rows, DC ZVA, MSR immediate,
    HINT) lifts through its whole-run register frame
(`Memory/UserSysFootprint`, burn-1). -/
@[expose] def v1Calls : List CallKind :=
  [.read, .readP, .write, .writeP, .writePO, .atomic, .setExclusive, .exclusivePass,
   .callSupervisor, .softwareBreakpoint, .spAlignmentFault, .branchTargetException, .undefinedFault,
   .fpAccessTrap, .takeException, .alignmentAbort, .barrier, .barrierExt,
   .profile, .checkSupervisorTrap, .gcsPush, .gcsPop, .pac,
   .load64B, .store64B, .store64BRet, .userSys]

/-- The v1 agreement profile, including the branch controls and cycle effects. -/
@[expose] def v1Profile : LiftProfile where
  config := debugLocs ++ btiLocs ++ simdAccessLocs ++ speLocs ++ memLocs ++ tcrLocs ++ gcsLocs
  kept := cycleLocs ++ speLocs ++ speWriteLocs ++ gcsLocs
  calls := v1Calls

end IsaWitness.Std.UserView
