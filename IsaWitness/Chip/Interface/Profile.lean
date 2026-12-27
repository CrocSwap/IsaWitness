/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public section

/-! Signed text (vocabulary.lean.txt,
    section IsaWitness.Chip); body verbatim (D593). Re-rooted per NAMEMAP (D591/D592). -/

namespace IsaWitness.Chip
open IsaWitness.ModelIface.Model

structure ByteSpan where
  start : Nat
  bytes : Nat
  deriving DecidableEq, Repr

/-- A register value known under a mask (an unobserved bit is distinguishable from an observed
    zero). -/
structure RegisterBits (width : Nat) where
  mask : BitVec width
  value : BitVec width
  deriving DecidableEq, Repr

def RegisterBits.holds {w : Nat} (b : RegisterBits w) (x : BitVec w) : Prop := x &&& b.mask =
    b.value &&& b.mask

inductive IdRegister where
  | midr | revidr | aidr | mpidr | ctr | dczid
  | aa64dfr0 | aa64dfr1 | aa64dfr2
  | aa64isar0 | aa64isar1 | aa64isar2 | aa64isar3
  | aa64mmfr0 | aa64mmfr1 | aa64mmfr2 | aa64mmfr3 | aa64mmfr4
  | aa64pfr0 | aa64pfr1 | aa64pfr2
  | aa64smfr0 | aa64zfr0 | aa64afr0 | aa64afr1
  deriving DecidableEq, Repr

inductive TlbBank where
  | instructionL1 | dataL1 | unifiedL2 | trbe | spe
  deriving DecidableEq, Repr

inductive TlbPageClass where
  | small | medium | large | allSizes
  deriving DecidableEq, Repr

structure TlbOrganization where
  entries : Nat
  /-- A fully associative bank has one way per entry. -/
  ways : Nat
  deriving DecidableEq, Repr

inductive BreakBeforeMakeLevel where
  | level0 | level1 | level2
  deriving DecidableEq, Repr

structure DebugResources where
  breakpoints : Nat
  watchpoints : Nat
  contextAwareBreakpoints : Nat

structure Microarchitecture where
  tlbBank : TlbBank → TlbPageClass → Option TlbOrganization
  walkCacheEntries : Option Nat
  physicalAddressBits : Option Nat
  maxSveVectorBits : Option Nat
  maxSmeVectorBits : Option Nat
  breakBeforeMake : Option BreakBeforeMakeLevel
  debugResources : Option DebugResources := none
  /-- Counter counts allowed by the core's integration options, when known. -/
  pmuEventCounterCounts : Option (List Nat) := none

structure Erratum where
  issuer : String
  erratumId : String
  deriving DecidableEq, Repr

/-- Classes of errata that change what an OS must do for TLB maintenance or address translation. -/
inductive ErratumClass where
  /-- A TLBI + DSB may complete before an affected memory access: the invalidation must be
      repeated. -/
  | repeatTlbi
  /-- A speculative AT instruction using an out-of-context regime can corrupt the TLB. -/
  | speculativeAt
  /-- An erratum in break-before-make handling of translation-table updates. -/
  | breakBeforeMake
  deriving DecidableEq, Repr

/-- One core (PE). `none` = not decided by the source; absence from an errata list decides nothing.
    -/
structure CoreProfile where
  implemented : Feature → Option Bool
  idRegister : IdRegister → Option (RegisterBits 64)
  microarchitecture : Microarchitecture
  erratumApplies : Erratum → Option Bool
  /-- Whether the core has SOME erratum of the class (`some false` only from a complete errata
      notice). -/
  erratumClass : ErratumClass → Option Bool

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
  lineBytes : Nat
  sharedBy : Fin peCount → Bool

inductive PlatformDevice where
  | interruptDistributor | interruptRedistributor | interruptTranslationService | serialConsole
  deriving DecidableEq, Repr

/-- One row of the chip's physical memory map. A device known only by its base address is
    `mmioBase`. -/
inductive PhysicalMapEntry where
  | ram (span : ByteSpan)
  | mmioBase (device : PlatformDevice) (address : Nat)
  | mmioSpan (device : PlatformDevice) (span : ByteSpan)
  deriving DecidableEq, Repr

/-- State the firmware sets before any OS runs (masked values: only the bits the source decides). -/
structure FirmwareState where
  scrEl3 : Option (RegisterBits 64)

/-- Observed physical grouping of the chip's cores. Cluster indices are local to this profile. -/
structure ClusterTopology (peCount : Nat) where
  clusterCount : Nat
  clusterOf : Fin peCount → Fin clusterCount

/-- Architectural shareability domains, independent of the cluster and shared-cache groupings.
Each known assignment is a partition of the PEs. -/
structure ShareabilityTopology (peCount : Nat) where
  innerDomain : Option (Fin peCount → Fin peCount)
  outerDomain : Option (Fin peCount → Fin peCount)

structure ChipProfile where
  peCount : Nat
  core : Fin peCount → CoreProfile
  cache : CacheIndex → Option (CacheGeometry peCount)
  memoryMap : List PhysicalMapEntry
  firmware : FirmwareState
  clusters : Option (ClusterTopology peCount) := none
  shareability : ShareabilityTopology peCount := ⟨none, none⟩

/-- The register file `r` is one of `c`'s: its MIDR and REVIDR meet the core's ID rows,
    and the model's feature bits
agree with every row the core DECIDES. It does not constrain the other ID registers: a state whose
feature bit says SVE and whose `ID_AA64PFR0_EL1.SVE` is 0 also matches. So a theorem with this
hypothesis covers more states than those of the real chip, and a witness that satisfies it need not
be a state of the booted machine. -/
def CoreMatches (c : CoreProfile) (r : Regs) : Prop :=
  (∀ b, c.idRegister .midr = some b → b.holds (Register.MIDR_EL1.get r)) ∧
  (∀ b, c.idRegister .revidr = some b → b.holds (Register.REVIDR_EL1.get r)) ∧
  (∀ f v, c.implemented f = some v → IsaWitness.Std.featureAt r f = v)


end IsaWitness.Chip
