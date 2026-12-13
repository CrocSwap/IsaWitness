/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Base.FormValid
public import IsaWitness.Forms.Api

/-!
# Liftability of a form to the user view (UserView [F], D578/D585)

`liftable P d` decides whether the generic projection theorem applies to the form data `d`: every
location its programs read is a user-view location, a location named by one of its context atoms,
or a configuration location of the profile `P`; every location it writes is a user-view location
or a kept location of `P`; every call has a kind `P` allows. It is a `Bool` over the lists
`d.reads`, `d.writes` and `d.calls`.

Who proves what (D585): Forms proves `Liftable I` for its instance (private per-family modules, by
evaluation); UserView proves `LiftableSound` and the generic projection; Release assembles them.
This module holds definitions only (C7). The text is v10's `Kit/UserView/Liftable/Defs.lean` and
`SystemProjection.lean`; the one change is that `liftable` reads a `FormData` (Base, D578) where
v10 read a `FormSpec` and a `FormEffects`.
-/

@[expose] public section
namespace IsaWitness.Std.UserView
open IsaWitness.Std
set_option autoImplicit false

/-! ## Location classes -/

/-- The register locations `projRegs` reads: GPRs, NZCV, `SP_EL0`, `_PC`, `PSTATE.EL`, the saved
return state `ELR_EL1-3` / `SPSR_EL1-3` (read when `EL ≠ 0`), the `Z` registers (the view keeps
their low 128 bits), `FPCR`, `FPSR`, `TPIDR_EL0`, `TPIDRRO_EL0`. -/
def userLocs : List Loc :=
  (List.finRange 31).map Loc.gpr ++ (List.finRange 32).map Loc.z ++
  [.nzcv, .field .SP_EL0, .field .«_PC», .pstate .EL, .field .FPCR, .field .FPSR,
   .bBitVec_64 .TPIDR_EL0, .bBitVec_64 .TPIDRRO_EL0,
   .bBitVec_64 .ELR_EL1, .bBitVec_64 .ELR_EL2, .bBitVec_64 .ELR_EL3,
   .bBitVec_64 .SPSR_EL1, .bBitVec_64 .SPSR_EL2, .bBitVec_64 .SPSR_EL3]

/-- The location a context atom reads, if it names one. `signal` atoms are vocabulary only (v2.4)
and name none. These locations only ENLARGE the set two runs must agree on; nothing here claims a
location is fixed. -/
def Atom.loc? : Atom → Option Loc
  | .feature _ _ => some (.field .FeatureImpl)
  | .variant _ _ => some (.field .VariantImplemented)
  | .pstate f _ => some (.pstate f)
  | .sys64 k _ _ _ => some (.bBitVec_64 k)
  | .sys32 k _ _ _ => some (.bBitVec_32 k)
  | .sys128 k _ _ _ => some (.bBitVec_128 k)
  | .sysBool k _ => some (.bBool k)
  | .sysInt k _ => some (.bInt k)
  | .signal _ _ => none

/-- Locations named by the form's context atoms (union over cases: an over-approximation, which
only strengthens the agreement premise). -/
def ctxLocs {form : Form} (d : FormData form) : List Loc :=
  d.cases.flatMap fun c => c.ctx.filterMap Atom.loc?

/-- A liftability profile: the configuration locations (fixed by the deployment profile or by an
"off" frame), the kept locations (non-user state a form may write: cycle-internal, or covered by a
frame or an L4 contract), and the allowed call kinds. -/
structure LiftProfile where
  config : List Loc
  kept : List Loc
  calls : List CallKind

/-- The read class of `d` under `P`. -/
def readClass (P : LiftProfile) {form : Form} (d : FormData form) : List Loc :=
  userLocs ++ ctxLocs d ++ P.config

/-- The write class under `P`. -/
def writeClass (P : LiftProfile) : List Loc := userLocs ++ P.kept

/-- **Liftable**, decidable from the form's data lists. -/
def liftable (P : LiftProfile) {form : Form} (d : FormData form) : Bool :=
  d.reads.all (· ∈ readClass P d) && d.writes.all (· ∈ writeClass P) &&
    d.calls.all (· ∈ P.calls)

/-- What `liftable` delivers: every case program reads only the read class, writes only the write
class and makes only the profile's calls. -/
structure Lifts (P : LiftProfile) {form : Form} (d : FormData form) : Prop where
  reads : ∀ c ∈ d.cases, ∀ (real : Type) [SailReal real] (x : d.Fields),
    (c.prog real x).Reads (readClass P d)
  writes : ∀ c ∈ d.cases, ∀ (real : Type) [SailReal real] (x : d.Fields),
    (c.prog real x).Writes (writeClass P)
  calls : ∀ c ∈ d.cases, ∀ (real : Type) [SailReal real] (x : d.Fields),
    (c.prog real x).Calls P.calls

/-! ## The profiles (v10 text) -/

/-- Debug halting state read by every form's readiness check: discharged by the debug-off frame. -/
def debugLocs : List Loc := [.bBitVec_32 ._EDSCR, .bBitVec_64 .MDCCSR_EL0]

/-- BTI state read by every form (branch-target check). `PSTATE.BTYPE` and the page's guarded
attribute are finding F3: proposed for the user view (BTYPE in `projRegs`, the guarded bit in the
fetch view); until then they are named here. -/
def btiLocs : List Loc := [.pstate .BTYPE, .bBool .InGuardedPage, .field .BTypeCompatible]

/-- SIMD and FP access control read by the SIMD forms (trap selection): fixed by the deployment
profile. -/
def simdAccessLocs : List Loc :=
  [.bBitVec_64 .CPACR_EL1, .bBitVec_64 .CPTR_EL2, .bBitVec_64 .CPTR_EL3, .bBitVec_64 .HCR_EL2,
   .bBitVec_64 .SCR_EL3, .bBitVec_64 .SMCR_EL1, .bBitVec_64 .SMCR_EL2, .bBitVec_64 .SMCR_EL3,
   .bBitVec_64 .ZCR_EL1, .bBitVec_64 .ZCR_EL2, .bBitVec_64 .ZCR_EL3, .pstate .SM, .pstate .nRW,
   .bInt .__max_implemented_smeveclen, .bInt .__max_implemented_sveveclen]

/-- Statistical-profiling sample state (read and written by the conditional-select family):
discharged by the SPE-off frame. -/
def speLocs : List Loc :=
  [.bBool .SPESampleInFlight, .bBitVec_64 .SPESampleEvents, .bBitVec_8 .SPESampleSubclass,
   .bBitVec_2 .SPESampleClass, .field .SPESampleOpType]

/-- Memory-access controls read by the load/store forms (v1.1; one named discharge each, none
assumed here):
* `SCTLR_EL1`, `SCTLR_EL2`: the EL0 SP alignment check reads the signed host bank,
  `IsaWitness.Chip.GB10.gb10_vhe_spBad` (`vheSctlrMask`).
* The MPAM banks: the access descriptor's PARTID/PMG are the NonSecure defaults on the VHE host,
  `IsaWitness.Chip.GB10.gb10_vhe_default_mpam` (`DefaultMpamDataSelectors`;
  `gb10_mpam_features`).
* `TSTATE`: no FEAT_TME on GB10, so the transactional state is never consulted,
  `IsaWitness.Chip.GB10.gb10_no_tme` / `gb10_tmeFlag_off`.
* `PSTATE.SP`: EL0t, `IsaWitness.Chip.GB10.pstateSp_of_el0t` / `agree_of_el0t_sp`. -/
def memLocs : List Loc :=
  [.bBitVec_64 .SCTLR_EL1, .bBitVec_64 .SCTLR_EL2,
   .bBitVec_64 .MPAM0_EL1, .bBitVec_64 ._MPAM1_EL1, .bBitVec_64 .MPAM2_EL2,
   .bBitVec_64 ._MPAM3_EL3, .bBitVec_64 .MPAMSM_EL1, .bBitVec_64 .MPAMIDR_EL1,
   .bBitVec_64 .MPAMHCR_EL2, .bBitVec_64 .MPAMVPMV_EL2,
   .bBitVec_64 .MPAMVPM0_EL2, .bBitVec_64 .MPAMVPM1_EL2, .bBitVec_64 .MPAMVPM2_EL2,
   .bBitVec_64 .MPAMVPM3_EL2, .bBitVec_64 .MPAMVPM4_EL2, .bBitVec_64 .MPAMVPM5_EL2,
   .bBitVec_64 .MPAMVPM6_EL2, .bBitVec_64 .MPAMVPM7_EL2,
   .field .TSTATE, .pstate .SP]

/-- SPE sample state written by the load/store sample (`SPESampleGeneralPurposeLoadStore` sets the
subclass-valid flag): part of `CycleAmbient` (Schema v2.4), kept by the debug/profiling-off frame
(`Debug.OffStmt.Quiet`). -/
def speWriteLocs : List Loc := [.bBool .SPESampleSubclassValid]

/-- Cycle-internal branch state covered by the cycle-factorization obligation. -/
def cycleLocs : List Loc :=
  [.bInt .SEE, .field .BTypeCompatible, .field .BTypeNext, .field .Branchtypetaken,
   .field .__BranchTaken]

/-- Translation controls used to form branch addresses. The deployment profile fixes the active
bank. -/
def tcrLocs : List Loc := [.bBitVec_64 .TCR_EL1, .bBitVec_64 .TCR_EL2]

/-- Guarded Control Stack controls and pointer. The GCS-off premise discharges their effects on
GB10 through `IsaWitness.Chip.GB10.gb10_no_gcs`. -/
def gcsLocs : List Loc := [.bBitVec_64 .GCSCRE0_EL1, .bBitVec_64 .HCRX_EL2, .bBitVec_64 .GCSPR_EL0]

/-- Calls lifted through the Translate view, exception library, quiet profiling and GCS-off
obligations, or the typed PAC call. The PAC call's readiness includes `PacTxSZWellFormed`. The
FEAT_LS64 memory calls (`load64B`, `store64B`, `store64BRet`) lift like `read`/`write`: their
write-frames are `Memory/LS64Footprints`, their successful runs keep `readCfg`
(`LdstKit.memLoad64B_readCfg`, `memStore64B_readCfg`). The v1 interpretation uses a sequential RMW
for `atomic`, an explicit choice for `exclusivePass`, framed monitor state for `setExclusive`, and
an exception outcome for `alignmentAbort`. `userSys` (EL0 system operations: MRS / MSR of the six
EL0 registers, keyed rows, DC ZVA, MSR immediate, HINT) lifts through its whole-run register frame
(`Memory/UserSysFootprint`, burn-1). -/
def v1Calls : List CallKind :=
  [.read, .readP, .write, .writeP, .writePO, .atomic, .setExclusive, .exclusivePass,
   .callSupervisor, .softwareBreakpoint, .spAlignmentFault, .branchTargetException, .undefinedFault,
   .fpAccessTrap, .takeException, .alignmentAbort, .barrier, .barrierExt,
   .profile, .checkSupervisorTrap, .gcsPush, .gcsPop, .pac,
   .load64B, .store64B, .store64BRet, .userSys]

/-- The v1 agreement profile, including the branch controls and cycle effects. -/
def v1Profile : LiftProfile where
  config := debugLocs ++ btiLocs ++ simdAccessLocs ++ speLocs ++ memLocs ++ tcrLocs ++ gcsLocs
  kept := cycleLocs ++ speLocs ++ speWriteLocs ++ gcsLocs
  calls := v1Calls

/-- The full system-selector programs also interpret the typed system dispatch and access traps. -/
def systemProfile : LiftProfile :=
  { v1Profile with calls := v1Profile.calls ++ [.sys, .systemAccessTrap] }

/-- Agreement for forms with separately interpreted debug, transactional, timed-wait and
pair-system effects. -/
def systemEffectsProfile : LiftProfile :=
  { systemProfile with
    config := systemProfile.config ++
      [.bBool .__isb_is_branch, .bBitVec_64 .HCRX_EL2, .bBitVec_64 .OSDLR_EL1,
       .bBitVec_64 .DBGPRCR_EL1, .bSignal .DBGEN, .bSignal .SPIDEN, .bSignal .RLPIDEN]
    calls := systemProfile.calls ++ [.debug, .failDsbTransaction, .timedWait, .sysInstr128] }

/-- The profile a form is lifted under: the smallest of the three whose calls cover the form's
calls, keyed on the data (D585). -/
def profileOf {form : Form} (d : FormData form) : LiftProfile :=
  if d.calls.any (· ∈ [.debug, .failDsbTransaction, .timedWait, .sysInstr128]) then
    systemEffectsProfile
  else if d.calls.any (· ∈ [.sys, .systemAccessTrap]) then systemProfile
  else v1Profile

/-! ## The statements -/

/-- Every form of the instance is liftable under its profile. Proved by Forms (D585), assembled by
Release. -/
def Liftable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V) : Prop :=
  ∀ f d, I.data f = some d → liftable (profileOf d) d = true

/-- Soundness of the checker: for valid data, `liftable P d = true` delivers the program facts (the
data's own lists are sound by `FormValid.reads_ok` / `writes_ok` / `calls_ok`; `liftable` puts them
inside the profile's classes). Proved in UserView (private), exported through `UserView.Export`. -/
def LiftableSound : Prop :=
  ∀ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop) (P : LiftProfile) {form : Form}
    (d : FormData form), FormValid d Q V → liftable P d = true → Lifts P d

end IsaWitness.Std.UserView
