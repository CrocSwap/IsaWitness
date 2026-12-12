import T0SyscallDeployment
import FamilyStaticInputs
import ArmCert.Profile.Data.Pce33f80dd0e340c73d9f792bbc0a2e2ce6b4410c3c3bc2e1cf73e718567fc75d.Semantic
import ArmCert.Profile.Registry.Ra740f81be2028b1deb84f22cd3cace968c906e6a04c68ce7e2ef681377783795.Model

/-! SUCCESSOR (V2) of Gb10LinuxDeployment (the V1 module is vendored by frozen Package B): stock premise v3g
(ratified: noTracer, noLockedMigration), Doug's sysctl locking route (exception E-STOCK-1), burn-5's fault-visit launch
fields, phase-indexed launch. The named GB10 / Linux 7.0.0-1019 deployment constant that cards fix (criteria A7; boss a18a / 0ac7):
the frozen v3f stock IRQ premise profile `gb10Profile`, burn-5's T0 syscall deployment (r3, seal 42e88f5a), the measured
profile `measuredGB10` as the machine-level profile predicate, and the admissions as NAMED definitions over an
explicit launch CONFIGURATION record (once per deployment, not a per-run recording; Option A, never `True`). -/

namespace ArmCertV1.Deployment.GB10LinuxV2

noncomputable section

open Sail ArmFull ArmFull.Functions ArmCertV1.L1.UserStep
open ArmCertV1.Premise.StockGB10 (Profile Admissions LockMode gb10Profile)
open ArmCertV1.Premise.T0Syscall (SyscallAdmissions t0Deployment)

set_option autoImplicit false

/-- Launch configuration of a first-slice T0 worker. Each flag is a configuration decision made by the launch
tooling for every run of the deployment; the admissions below are named conditions over it. -/
structure LaunchConfiguration where
  staticBinary : Bool
  immutableFilesystem : Bool
  singleThread : Bool
  noWritableSharedMappings : Bool
  /-- no io_uring, AIO, perf or packet-mmap rings, no in-flight async I/O or DMA into task memory -/
  noKernelWrittenRings : Bool
  /-- no tracer: no ptrace attach, no process_vm_writev or /proc/pid/mem writers (ptrace_scope as a means) -/
  noTracer : Bool
  noUprobes : Bool
  /-- no self-hosted debug user (ptrace, perf hw breakpoints, kgdb) on ANY CPU for the run -/
  noSelfHostedDebugUsers : Bool
  perfUserAccessOff : Bool
  /-- no handler for synchronous fault signals and no other signal source (forced fault signals ignore blocking) -/
  noSignalDelivery : Bool
  /-- glibc rseq registration at TPIDR_EL0 + __rseq_offset (or unregistered), TPIDR_EL0 never rewritten -/
  rseqAtGlibcOffset : Bool
  noRseqCriticalSections : Bool
  /-- no seccomp, no syscall user dispatch, no BPF / audit syscall rewriting -/
  noSyscallInterposition : Bool
  /-- the task runs only on cores with the model feature set of the profile -/
  homogeneousFeatures : Bool
  lockMode : LockMode
  /-- the locked ranges are locked (mlockall MCL_CURRENT|MCL_FUTURE or mlock) and pre-touched, THP off -/
  lockedPretouched : Bool
  /-- vm.compact_unevictable_allowed = 0, CmaTotal = 0, no memory offline, no external migrate_pages / move_pages
  (E-STOCK-1, Doug 2026-12-02 13:35Z sysctl route) -/
  noLockedMigration : Bool
  /-- no userfaultfd registration on the task (vm.unprivileged_userfaultfd = 0, no privileged registrar) -/
  noUserfaultfd : Bool
  /-- the mappings are the static binary's PT_LOADs on the immutable filesystem, the vDSO / vvar, and private
  anonymous memory; no mprotect / mremap / madvise of an immutable range adds write rights to it -/
  staticMappingsOnly : Bool
  /-- the launcher sets prctl(PR_SET_THP_DISABLE) (MMF_DISABLE_THP, kept across execve): no THP / mTHP fault folio -/
  thpDisabled : Bool
  /-- kernel.numa_balancing = 0 (GB10 is one node): no NUMA hinting faults or NUMA migration -/
  numaBalancingOff : Bool
  /-- mlockall's populate reaches every page (memory.min ≥ footprint, RLIMIT_MEMLOCK unlimited; obligation O6) -/
  populateSucceeds : Bool
  /-- the write target (fd 1) is a copying target: a regular file on non-DAX ext4 opened without O_DIRECT, or a tty
  with the N_TTY line discipline, and it is not mapped into the task (T0 r2 `copyingWriteTarget`) -/
  copyingWriteTarget : Bool

/-! Named admissions over a launch configuration (visible in every consumer premise list). -/
/-- In the unlocked (startup) phase, "no other agent changes the task's mappings" is read as: only content-preserving
kernel MM (reclaim, compaction, migration; burn-2's KernelMMEffect) changes them; the clauses it gates stay true. -/
def SingleWriterEL0Of (c : LaunchConfiguration) : Prop :=
  c.staticBinary = true ∧ c.immutableFilesystem = true ∧ c.singleThread = true ∧
    c.noWritableSharedMappings = true ∧ c.noKernelWrittenRings = true ∧ c.noTracer = true ∧ c.noUprobes = true
def RseqRegistrationOf (c : LaunchConfiguration) : Prop := c.rseqAtGlibcOffset = true
def NoSignalDeliveryOf (c : LaunchConfiguration) : Prop := c.noSignalDelivery = true
def NoRseqAbortOf (c : LaunchConfiguration) : Prop := c.noRseqCriticalSections = true
def NoSelfHostedDebugOf (c : LaunchConfiguration) : Prop := c.noSelfHostedDebugUsers = true
def NoUserPerfOf (c : LaunchConfiguration) : Prop := c.perfUserAccessOff = true
def HomogeneousFeaturesOf (c : LaunchConfiguration) : Prop := c.homogeneousFeatures = true
def LockedResidentOf (c : LaunchConfiguration) : Prop := c.lockedPretouched = true ∧ c.noLockedMigration = true
def NoLockedMigrationOf (c : LaunchConfiguration) : Prop := c.noLockedMigration = true
def NoTracerOf (c : LaunchConfiguration) : Prop := c.noTracer = true
def NoUserfaultfdOf (c : LaunchConfiguration) : Prop := c.noUserfaultfd = true
def StaticMappingsOnlyOf (c : LaunchConfiguration) : Prop := c.staticMappingsOnly = true
def NoHugeFaultsOf (c : LaunchConfiguration) : Prop := c.thpDisabled = true
def NoNumaBalancingOf (c : LaunchConfiguration) : Prop := c.numaBalancingOff = true
def PopulateSucceedsOf (c : LaunchConfiguration) : Prop := c.populateSucceeds = true
def NoSyscallInterpositionOf (c : LaunchConfiguration) : Prop := c.noSyscallInterposition = true ∧ c.noTracer = true
def CopyingWriteTargetOf (c : LaunchConfiguration) : Prop := c.copyingWriteTarget = true

def admissionsOf (c : LaunchConfiguration) : SyscallAdmissions where
  singleWriterEL0 := SingleWriterEL0Of c
  rseqRegistration := RseqRegistrationOf c
  noSignalDelivery := NoSignalDeliveryOf c
  noRseqAbort := NoRseqAbortOf c
  noSelfHostedDebug := NoSelfHostedDebugOf c
  noUserPerf := NoUserPerfOf c
  homogeneousFeatures := HomogeneousFeaturesOf c
  lockMode := c.lockMode
  lockedResident := LockedResidentOf c
  noTracer := NoTracerOf c
  noLockedMigration := NoLockedMigrationOf c
  noSyscallInterposition := NoSyscallInterpositionOf c
  copyingWriteTarget := CopyingWriteTargetOf c

/-- Launch configuration of the first-slice FUNCTION cards (FE.square, IRQ-only windows; boss 5dc2): UNLOCKED.
On stock GB10, compaction migrates mlocked pages (compact_unevictable_allowed = 1), so the frozen v3f `locked`
clause (same PA under lock) would be false under a locked mode; unlocked makes it vacuous, and v3f's conditional
readable-at-both-endpoints memory clause is true (a page that becomes unreadable ends the window as an unfinished
prefix). -/
def firstSliceFunctionLaunch : LaunchConfiguration where
  staticBinary := true
  immutableFilesystem := true
  singleThread := true
  noWritableSharedMappings := true
  noKernelWrittenRings := true
  noTracer := true
  noUprobes := true
  noSelfHostedDebugUsers := true
  perfUserAccessOff := true
  noSignalDelivery := true
  rseqAtGlibcOffset := true
  noRseqCriticalSections := true
  noSyscallInterposition := true
  homogeneousFeatures := true
  lockMode := .unlocked
  lockedPretouched := false
  noLockedMigration := false
  noUserfaultfd := true
  staticMappingsOnly := true
  thpDisabled := true
  numaBalancingOff := true
  populateSucceeds := false
  copyingWriteTarget := true

/-- Launch configuration of the T0 PROGRAM (syscall-bearing; fully locked + pre-touched so T0's `WritePassage.frame`
is asserted). Lock mode decided by Doug (E-STOCK-1, sysctl route): mlocked pages are not migrated
(noLockedMigration), so v3g's same-PA `locked` clause holds under its admission. Not used by `gb10LinuxDeployment`. -/
def t0ProgramLaunch : LaunchConfiguration :=
  { firstSliceFunctionLaunch with lockMode := .fullyLocked, lockedPretouched := true, noLockedMigration := true, populateSucceeds := true }

/-- Phase-indexed launch (burn-5): the mlock state is dropped at execve (fork.c:1113-1116), so the startup phase runs
unlocked. -/
def phaseLaunch (c : LaunchConfiguration) : LockMode → LaunchConfiguration
  | .unlocked => { c with lockMode := .unlocked, lockedPretouched := false }
  | m => { c with lockMode := m }

/-! ## r4f (boss 7c56, Doug): profile tie and SPE admission -/

/-- The feature keys of the ratified profile's registry (Ra740f81b). -/
abbrev GB10ProfileKey := ArmCert.Profile.Registry.Ra740f81be2028b1deb84f22cd3cace968c906e6a04c68ce7e2ef681377783795.Feature

/-- The `implemented` rows that the ratified GB10 profile Pce33f80d DECIDES, plus Doug's one r4f row,
FEAT_GCS = false. Authority for that row: burn-5 check 31721d02 on RAW-IDREGS 5442974c, where ID_AA64PFR1_EL1.GCS = 0 on
all 20 CPUs. Pce33f80d itself leaves GCS undecided (`gb10Ratified_gcs_undecided`), so this EXTENDS it: wherever
Pce33f80d decides a row, this agrees (`gb10DecidedFeature_extends`). No other undecided row is decided here; in
particular, not the 15 crypto/SPE rows that the raw registers show present. -/
def gb10DecidedFeature : GB10ProfileKey → Option Bool
  | .k_FEAT_GCS => some false
  | k => ArmCert.Profile.Data.Pce33f80dd0e340c73d9f792bbc0a2e2ce6b4410c3c3bc2e1cf73e718567fc75d.semanticValue (.implemented k)

theorem gb10Ratified_gcs_undecided :
    ArmCert.Profile.Data.Pce33f80dd0e340c73d9f792bbc0a2e2ce6b4410c3c3bc2e1cf73e718567fc75d.semanticValue
      (.implemented .k_FEAT_GCS) = none := rfl

theorem gb10DecidedFeature_extends (k : GB10ProfileKey) (b : Bool)
    (h : ArmCert.Profile.Data.Pce33f80dd0e340c73d9f792bbc0a2e2ce6b4410c3c3bc2e1cf73e718567fc75d.semanticValue
      (.implemented k) = some b) : gb10DecidedFeature k = some b := by
  cases k <;> first | exact h | (simp [gb10Ratified_gcs_undecided] at h)

/-- PROFILE TIE (r4f, closes PROFILE GAP 3107): the machine's FeatureImpl agrees with the ratified profile on every
`implemented` row it decides (plus the r4f GCS row). It is read through the canonical lookup
`ArmCert.Interface.Gen.Features.valueAt` (`m.regs.FeatureImpl[num_of_Feature f]`), keyed by the registry's generated
`toModel` map. Rows the profile leaves undecided stay free. Plain English: "the model's feature switches are
the ratified GB10 profile's, at every cut". -/
def FeaturesMatchProfile (m : Machine) : Prop :=
  ∀ (k : GB10ProfileKey) (b : Bool), gb10DecidedFeature k = some b →
    ArmCert.Interface.Gen.Features.valueAt m
      (ArmCert.Profile.Registry.Ra740f81be2028b1deb84f22cd3cace968c906e6a04c68ce7e2ef681377783795.Model.toModel k) = b

/-- The machine-level form of the r4f ADMISSION `noSPEProfiling` (Doug: "no SPE profiling of the task during the
CALL WINDOW"; the same family as `noTracer`: declared, not derived). Either the profiling buffer is disabled
(PMBLIMITR_EL1.E, bit 0, is 0), or EL0 sampling is disabled for both the EL1&0 regime (PMSCR_EL1.E0SPE, bit 0) and the
VHE host EL2&0 regime that T0's EL0 runs in (PMSCR_EL2.E0HSPE, bit 0).
r9 (boss 57d0): this is NOT a conjunct of `matchesGB10`. Requiring it at every cut would exclude executions that are
profiled OUTSIDE the call window. It is consumed ONLY at the call window's cuts, by burn-6's B-peer window clause
(CallEnvironmentRespectsPeer), gated on the declared admission. -/
def NoSPEProfilingAt (m : Machine) : Prop :=
  (Register.PMBLIMITR_EL1.get m.regs)[0] = false ∨
    ((Register.PMSCR_EL1.get m.regs)[0] = false ∧ (Register.PMSCR_EL2.get m.regs)[0] = false)

/-- Machine-level profile match from the measured profile: the machine runs on one of the 20 measured GB10 PEs
(MIDR_EL1 / REVIDR_EL1 of `measuredGB10.pe`, the same registers `StaticDeployment.profileAt` checks).
r4f: plus the FeatureImpl tie to the ratified profile (`FeaturesMatchProfile`, which closes PROFILE GAP 3107), at
every cut the deployment matches. SPE is NOT here: it is window-scoped (`NoSPEProfilingAt`, see there). -/
def matchesGB10 (m : Machine) : Prop :=
  (∃ pe ∈ ArmCertV1.Family.measuredGB10.pe,
    Register.MIDR_EL1.get m.regs = pe.midr ∧ Register.REVIDR_EL1.get m.regs = pe.revidr) ∧
  FeaturesMatchProfile m

/-- The tie decides the features the proofs need, with no launch admission: TME and GCS are off in the model,
and SVE and MTE (EL0 instructions) are on. SPE itself is present on GB10 (undecided in the profile). SPE sampling is
excluded by the admission `NoSPEProfilingAt`, not by a feature row. -/
theorem matchesGB10_features {m : Machine} (h : matchesGB10 m) :
    ArmCert.Interface.Gen.Features.valueAt m .FEAT_TME = false ∧
    ArmCert.Interface.Gen.Features.valueAt m .FEAT_GCS = false ∧
    ArmCert.Interface.Gen.Features.valueAt m .FEAT_SVE = true ∧
    ArmCert.Interface.Gen.Features.valueAt m .FEAT_MTE = true :=
  ⟨h.2 .k_FEAT_TME false rfl, h.2 .k_FEAT_GCS false rfl,
   h.2 .k_FEAT_SVE true rfl, h.2 .k_FEAT_MTE true rfl⟩

/-- THE named deployment constant for the first-slice FUNCTION cards (unlocked launch). -/
def gb10LinuxDeployment : ArmCertV1.Family.SpinePilot.SpineDeployment :=
  t0Deployment gb10Profile (admissionsOf firstSliceFunctionLaunch) matchesGB10

/-- The T0 PROGRAM deployment (fully locked launch; lock mode pending Doug, see `t0ProgramLaunch`). -/
def t0ProgramDeployment : ArmCertV1.Family.SpinePilot.SpineDeployment :=
  t0Deployment gb10Profile (admissionsOf t0ProgramLaunch) matchesGB10

theorem gb10LinuxDeployment_regime : gb10LinuxDeployment.regime = .vhe := rfl

/-- The function launch declares every admission except `lockedResident` (unlocked: the locked set is empty). -/
theorem firstSliceFunction_declares :
    SingleWriterEL0Of firstSliceFunctionLaunch ∧ RseqRegistrationOf firstSliceFunctionLaunch ∧
    NoSignalDeliveryOf firstSliceFunctionLaunch ∧ NoRseqAbortOf firstSliceFunctionLaunch ∧
    NoSelfHostedDebugOf firstSliceFunctionLaunch ∧ NoUserPerfOf firstSliceFunctionLaunch ∧
    HomogeneousFeaturesOf firstSliceFunctionLaunch ∧ NoSyscallInterpositionOf firstSliceFunctionLaunch ∧
    CopyingWriteTargetOf firstSliceFunctionLaunch ∧ ¬ LockedResidentOf firstSliceFunctionLaunch := by
  simp [SingleWriterEL0Of, RseqRegistrationOf, NoSignalDeliveryOf, NoRseqAbortOf, NoSelfHostedDebugOf, NoUserPerfOf,
    HomogeneousFeaturesOf, LockedResidentOf, NoSyscallInterpositionOf, CopyingWriteTargetOf, firstSliceFunctionLaunch]

/-- Unlocked: no VA is in the locked set of the function launch. -/
theorem firstSliceFunction_unlocked (va : BitVec 64) : ¬ firstSliceFunctionLaunch.lockMode.locked va := fun h => h

/-- The T0 program launch is fully locked and declares `lockedResident`. -/
theorem t0Program_locked (va : BitVec 64) : t0ProgramLaunch.lockMode.locked va ∧ LockedResidentOf t0ProgramLaunch :=
  ⟨trivial, rfl, rfl⟩

#print axioms gb10LinuxDeployment_regime
#print axioms firstSliceFunction_declares
#print axioms firstSliceFunction_unlocked
#print axioms t0Program_locked
#print axioms gb10DecidedFeature_extends
#print axioms gb10Ratified_gcs_undecided
#print axioms FeaturesMatchProfile
#print axioms NoSPEProfilingAt
#print axioms matchesGB10
#print axioms matchesGB10_features
end -- noncomputable section (ct-1 n2: the classifier runs Sail's pending check)

end ArmCertV1.Deployment.GB10LinuxV2
