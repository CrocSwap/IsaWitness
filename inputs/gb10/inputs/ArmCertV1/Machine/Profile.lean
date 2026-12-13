module
public import ArmFull.Defs

@[expose] public section

set_option autoImplicit false

namespace ArmCertV1.Machine

/-- Exception-level topology. Sail selects the effective regime and stage from the reached state. -/
inductive HostRegime where
  | vheHost
  | guest
  | noEL2
  deriving DecidableEq, Repr

/-- Lock status at a cut. A single process window may cross several modes. -/
inductive LockMode where
  | unlocked
  | partlyLocked
  | fullyLocked
  deriving DecidableEq, Repr

structure DocumentRef where
  documentId : String
  locator : String
  sha256 : String
  deriving DecidableEq, Repr

structure ArtifactRef where
  sha256 : String
  locator : String
  deriving DecidableEq, Repr

inductive Evidence where
  | vendor (document : DocumentRef)
  | readback (capture : ArtifactRef)
  | el0Observation (capture : ArtifactRef)
  | sourceDerived (source : DocumentRef) (inputs : Array ArtifactRef)
  deriving DecidableEq, Repr

/-- Outside the reported scope there is no value to put into the model. -/
inductive Observation (α : Type) where
  | known (value : α) (evidence : Evidence)
  | unknown
  | unavailable (reason : String) (evidence : Evidence)
  | conditional (condition : String) (evidence : Evidence)
  | conflict (first second : Evidence)
  deriving Repr

structure BitLength where
  bits : Nat
  deriving DecidableEq, Repr

structure ByteLength where
  bytes : Nat
  deriving DecidableEq, Repr

structure ByteSpan where
  start : ArmFull.FullAddress
  bytes : Nat

/-- Persist the mask, so an unobserved bit remains distinguishable from an observed zero. -/
structure RegisterBits (width : Nat) where
  mask : BitVec width
  value : BitVec width
  deriving DecidableEq, Repr

/-- Each mask retains its own evidence grade. The resolver must check that
overlapping observations agree before producing a combined model input. -/
abbrev RegisterEvidence (width : Nat) := Array (Observation (RegisterBits width))

inductive IdRegister where
  | midr | revidr | aidr | mpidr
  | aa64dfr0 | aa64dfr1 | aa64dfr2
  | aa64isar0 | aa64isar1 | aa64isar2 | aa64isar3
  | aa64mmfr0 | aa64mmfr1 | aa64mmfr2 | aa64mmfr3 | aa64mmfr4
  | aa64pfr0 | aa64pfr1 | aa64pfr2
  | aa64smfr0 | aa64zfr0 | aa64afr0 | aa64afr1
  deriving DecidableEq, Repr

inductive TranslationBank where
  | el1 | el2
  deriving DecidableEq, Repr

/-- Raw architectural bank names. In a guest, the host controls and guest-visible
bank samples have separate provenance. -/
inductive ControlRegister where
  | hcrEl2 | hcrxEl2 | vtcrEl2 | vttbrEl2
  | scrEl3 | cptrEl3 | zcrEl3 | smcrEl3 | mdcrEl3
  | gpccrEl3 | spmaccessrEl3
  | cptrEl2 | mdcrEl2 | cpacrEl1 | pmblimitrEl1 | pmscrEl1
  | mdscrEl1 | amuserenrEl0
  | tcr (bank : TranslationBank) | tcr2 (bank : TranslationBank)
  | ttbr0 (bank : TranslationBank) | ttbr1 (bank : TranslationBank)
  | sctlr (bank : TranslationBank) | sctlr2 (bank : TranslationBank)
  | mair (bank : TranslationBank) | mair2 (bank : TranslationBank)
  | pir (bank : TranslationBank) | pire0 (bank : TranslationBank)
  | por (bank : TranslationBank) | porEl0
  | zcr (bank : TranslationBank) | smcr (bank : TranslationBank)
  | vbar (bank : TranslationBank)
  | cntfrqEl0 | cntkctlEl1 | cnthctlEl2
  | ctrEl0 | dczidEl0 | clidrEl1
  deriving DecidableEq, Repr

/-- Raw storage binding. Effective aliases and slices are selected by
the frozen Sail operations on a reached state. -/
def ControlRegister.storage : ControlRegister →
    Sigma (fun width : Nat => Sail.ConcurrencyInterfaceV1.RegisterRef ArmFull.Regs (BitVec width))
  | .hcrEl2 => ⟨64, ArmFull.Register.HCR_EL2⟩
  | .hcrxEl2 => ⟨64, ArmFull.Register.HCRX_EL2⟩
  | .vtcrEl2 => ⟨64, ArmFull.Register.VTCR_EL2⟩
  | .vttbrEl2 => ⟨128, ArmFull.Register._VTTBR_EL2⟩
  | .scrEl3 => ⟨64, ArmFull.Register.SCR_EL3⟩
  | .cptrEl3 => ⟨64, ArmFull.Register.CPTR_EL3⟩
  | .zcrEl3 => ⟨64, ArmFull.Register.ZCR_EL3⟩
  | .smcrEl3 => ⟨64, ArmFull.Register.SMCR_EL3⟩
  | .mdcrEl3 => ⟨64, ArmFull.Register.MDCR_EL3⟩
  | .gpccrEl3 => ⟨64, ArmFull.Register.GPCCR_EL3⟩
  | .spmaccessrEl3 => ⟨64, ArmFull.Register.SPMACCESSR_EL3⟩
  | .cptrEl2 => ⟨64, ArmFull.Register.CPTR_EL2⟩
  | .mdcrEl2 => ⟨64, ArmFull.Register.MDCR_EL2⟩
  | .cpacrEl1 => ⟨64, ArmFull.Register.CPACR_EL1⟩
  | .pmblimitrEl1 => ⟨64, ArmFull.Register.PMBLIMITR_EL1⟩
  | .pmscrEl1 => ⟨64, ArmFull.Register.PMSCR_EL1⟩
  | .mdscrEl1 => ⟨64, ArmFull.Register.MDSCR_EL1⟩
  | .amuserenrEl0 => ⟨64, ArmFull.Register.AMUSERENR_EL0⟩
  | .tcr .el1 => ⟨64, ArmFull.Register.TCR_EL1⟩
  | .tcr .el2 => ⟨64, ArmFull.Register.TCR_EL2⟩
  | .tcr2 .el1 => ⟨64, ArmFull.Register.TCR2_EL1⟩
  | .tcr2 .el2 => ⟨64, ArmFull.Register.TCR2_EL2⟩
  | .ttbr0 .el1 => ⟨128, ArmFull.Register._TTBR0_EL1⟩
  | .ttbr0 .el2 => ⟨128, ArmFull.Register._TTBR0_EL2⟩
  | .ttbr1 .el1 => ⟨128, ArmFull.Register._TTBR1_EL1⟩
  | .ttbr1 .el2 => ⟨128, ArmFull.Register.TTBR1_EL2⟩
  | .sctlr .el1 => ⟨64, ArmFull.Register.SCTLR_EL1⟩
  | .sctlr .el2 => ⟨64, ArmFull.Register.SCTLR_EL2⟩
  | .sctlr2 .el1 => ⟨64, ArmFull.Register.SCTLR2_EL1⟩
  | .sctlr2 .el2 => ⟨64, ArmFull.Register.SCTLR2_EL2⟩
  | .mair .el1 => ⟨64, ArmFull.Register.MAIR_EL1⟩
  | .mair .el2 => ⟨64, ArmFull.Register.MAIR_EL2⟩
  | .mair2 .el1 => ⟨64, ArmFull.Register.MAIR2_EL1⟩
  | .mair2 .el2 => ⟨64, ArmFull.Register.MAIR2_EL2⟩
  | .pir .el1 => ⟨64, ArmFull.Register.PIR_EL1⟩
  | .pir .el2 => ⟨64, ArmFull.Register.PIR_EL2⟩
  | .pire0 .el1 => ⟨64, ArmFull.Register.PIRE0_EL1⟩
  | .pire0 .el2 => ⟨64, ArmFull.Register.PIRE0_EL2⟩
  | .por .el1 => ⟨64, ArmFull.Register.POR_EL1⟩
  | .por .el2 => ⟨64, ArmFull.Register.POR_EL2⟩
  | .porEl0 => ⟨64, ArmFull.Register.POR_EL0⟩
  | .zcr .el1 => ⟨64, ArmFull.Register.ZCR_EL1⟩
  | .zcr .el2 => ⟨64, ArmFull.Register.ZCR_EL2⟩
  | .smcr .el1 => ⟨64, ArmFull.Register.SMCR_EL1⟩
  | .smcr .el2 => ⟨64, ArmFull.Register.SMCR_EL2⟩
  | .vbar .el1 => ⟨64, ArmFull.Register.VBAR_EL1⟩
  | .vbar .el2 => ⟨64, ArmFull.Register.VBAR_EL2⟩
  | .cntfrqEl0 => ⟨64, ArmFull.Register.CNTFRQ_EL0⟩
  | .cntkctlEl1 => ⟨64, ArmFull.Register.CNTKCTL_EL1⟩
  | .cnthctlEl2 => ⟨64, ArmFull.Register.CNTHCTL_EL2⟩
  | .ctrEl0 => ⟨64, ArmFull.Register.CTR_EL0⟩
  | .dczidEl0 => ⟨64, ArmFull.Register.DCZID_EL0⟩
  | .clidrEl1 => ⟨64, ArmFull.Register.CLIDR_EL1⟩

def ControlRegister.width (register : ControlRegister) : Nat := register.storage.1

def ControlRegister.ref (register : ControlRegister) :
    Sail.ConcurrencyInterfaceV1.RegisterRef ArmFull.Regs (BitVec register.width) :=
  register.storage.2

inductive TlbBank where
  | instructionL1 | dataL1 | unifiedL2 | trbe | spe
  deriving DecidableEq, Repr

inductive TlbPageClass where
  | small | medium | large | allSizes
  deriving DecidableEq, Repr

structure TlbOrganization where
  entries : Nat
  /-- A fully associative bank has one way per reported entry. -/
  ways : Nat
  deriving DecidableEq, Repr

inductive BreakBeforeMakeLevel where
  | level0 | level1 | level2
  deriving DecidableEq, Repr

structure Microarchitecture where
  tlbBank : TlbBank → TlbPageClass → Observation TlbOrganization
  walkCacheEntries : Observation Nat
  physicalAddressWidth : Observation BitLength
  maxSveVectorLength : Observation BitLength
  maxSmeVectorLength : Observation BitLength
  breakBeforeMake : Observation BreakBeforeMakeLevel

structure Erratum where
  issuer : String
  erratumId : String
  deriving DecidableEq, Repr

inductive CacheKind where
  | instruction | data | unified
  deriving DecidableEq, Repr

structure CacheIndex where
  level : Nat
  kind : CacheKind
  instanceId : Nat
  deriving DecidableEq, Repr

structure CacheGeometry (peCount : Nat) where
  sets : Nat
  ways : Nat
  lineLength : ByteLength
  sharedBy : Fin peCount → Bool

structure CoreProfile where
  /-- Architectural implementation features, keyed by the frozen model enum. -/
  implemented : ArmFull.Feature → Observation Bool
  /-- Physical ID registers, scoped to this PE by the enclosing profile. -/
  idRegister : IdRegister → RegisterEvidence 64
  microarchitecture : Microarchitecture
  /-- Absence from an errata inventory conveys no information about applicability. -/
  erratumApplies : Erratum → Observation Bool

/-- OS-visible ID values and feature exposure can differ from the implementation. -/
structure OsVisibleProfile where
  bootId : String
  kernelRelease : String
  guestGeneration : Option String
  regime : HostRegime
  idRegister : IdRegister → RegisterEvidence 64
  exposed : ArmFull.Feature → Observation Bool

inductive EntryCut where
  | firstUserEntry
  | callerEntry
  deriving DecidableEq, Repr

structure EntrySubject where
  bootId : String
  addressSpaceGeneration : String
  threadGeneration : String
  guestGeneration : Option String
  cut : EntryCut
  deriving DecidableEq, Repr

/-- A scoped observation of the caller, independent of the physical feature table. -/
structure EntrySample (peCount : Nat) where
  subject : EntrySubject
  pe : Fin peCount
  regime : HostRegime
  control : (register : ControlRegister) → RegisterEvidence register.width
  savedPstate : RegisterEvidence 64
  sveVectorLength : Observation ByteLength
  smeVectorLength : Observation ByteLength

/-- Boot-scoped control evidence, kept separate from caller-entry readbacks. -/
structure BootSample (peCount : Nat) where
  bootId : String
  pe : Fin peCount
  regime : HostRegime
  control : (register : ControlRegister) → RegisterEvidence register.width

structure FirmwareIdentity where
  bootId : String
  systemRelease : Observation String
  normalWorldLoader : Observation ArtifactRef
  el3Runtime : Observation ArtifactRef
  securePartitionManager : Observation ArtifactRef
  securePartition : Nat → Observation ArtifactRef

inductive PlatformDevice where
  | interruptDistributor
  | interruptRedistributor
  | interruptTranslationService
  | serialConsole
  deriving DecidableEq, Repr

inductive PhysicalMapEntry where
  | earlyRam (span : ByteSpan)
  | mmioBase (device : PlatformDevice) (address : ArmFull.FullAddress)
  | mmioSpan (device : PlatformDevice) (span : ByteSpan)

/-- Reported platform topology at boot. Sharing or occupying these
addresses at a reached cut requires separate runtime authority. -/
structure BootMemoryMap where
  bootId : String
  entries : Array (Observation PhysicalMapEntry)

/-- Canonical data package. Membership and agreement at reached cuts are downstream
obligations. -/
structure Profile where
  profileId : String
  inputManifest : ArtifactRef
  peCount : Nat
  /-- Map the typed PE index to the Linux CPU number used by the capture. -/
  linuxCpu : Fin peCount → Nat
  core : Fin peCount → CoreProfile
  cache : CacheIndex → Observation (CacheGeometry peCount)
  osVisible : Fin peCount → Array OsVisibleProfile
  boot : Array (BootSample peCount)
  callerEntry : Array (EntrySample peCount)
  firmware : Array FirmwareIdentity
  memoryMaps : Array BootMemoryMap

/-- A finite, named family points to generated profiles by a typed index. -/
structure Family where
  profileCount : Nat
  profile : Fin profileCount → Profile

end ArmCertV1.Machine
