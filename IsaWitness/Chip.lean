/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import ArmFull
public import IsaWitness.Std.Base.Features

@[expose] public section

/-! # IsaWitness.Chip: L2, chip facts in chip-generic form

A chip is a finite set of cores, each with its OWN feature rows and ID registers, so heterogeneous chips are expressible
and homogeneity is a derived property of an instance. It also carries caches, the platform physical memory map
(DRAM and device windows) and the firmware-set state.

Facts only: every field is a value (`Option` where it is not decided). Where a value came from is recorded outside
these definitions; nothing here depends on a recording.
Imports: L0 (ArmFull) and L1 (`IsaWitness.Std`) only.

Model vs chip: the frozen Sail model routes physical accesses whose PA[55:16] equals `GIC_BASE` or
`UART_BASE` to its own device models. Those are MODEL constants, not facts about any chip. A chip's real devices are
recorded in its `memoryMap`. `ModelDeviceWindow` names the model's windows; `ChipDeviceAt` names the chip's. -/
open Sail ArmFull ArmFull.Functions
namespace IsaWitness.Chip
set_option autoImplicit false

/-! ## Values -/

structure ByteSpan where
  start : Nat
  bytes : Nat
  deriving DecidableEq, Repr

def ByteSpan.contains (s : ByteSpan) (pa : Nat) : Prop := s.start ≤ pa ∧ pa < s.start + s.bytes

instance (s : ByteSpan) (pa : Nat) : Decidable (s.contains pa) := by unfold ByteSpan.contains; infer_instance

/-- A register value known under a mask (an unobserved bit is distinguishable from an observed zero). -/
structure RegisterBits (width : Nat) where
  mask : BitVec width
  value : BitVec width
  deriving DecidableEq, Repr

def RegisterBits.holds {w : Nat} (b : RegisterBits w) (x : BitVec w) : Prop := x &&& b.mask = b.value &&& b.mask

instance {w : Nat} (b : RegisterBits w) (x : BitVec w) : Decidable (b.holds x) := by
  unfold RegisterBits.holds; infer_instance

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
  /-- A TLBI + DSB may complete before an affected memory access: the invalidation must be repeated. -/
  | repeatTlbi
  /-- A speculative AT instruction using an out-of-context regime can corrupt the TLB. -/
  | speculativeAt
  /-- An erratum in break-before-make handling of translation-table updates. -/
  | breakBeforeMake
  deriving DecidableEq, Repr

/-- One core (PE). `none` = not decided by the source; absence from an errata list decides nothing. -/
structure CoreProfile where
  implemented : Feature → Option Bool
  idRegister : IdRegister → Option (RegisterBits 64)
  microarchitecture : Microarchitecture
  erratumApplies : Erratum → Option Bool
  /-- Whether the core has SOME erratum of the class (`some false` only from a complete errata notice). -/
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

/-- One row of the chip's physical memory map. A device known only by its base address is `mmioBase`. -/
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

def ctrField (core : CoreProfile) (lo : Nat) : Option Nat := do
  let bits ← core.idRegister .ctr
  if bits.mask.extractLsb' lo 4 == 0xf#4 then
    some (bits.value.extractLsb' lo 4).toNat
  else none

/-- CTR_EL0.ERG reports the maximum reservation-granule size in log2(words).
Zero leaves the size unspecified. -/
def CoreProfile.maxExclusiveReservationBytes (core : CoreProfile) : Option Nat := do
  let n ← ctrField core 20
  if n = 0 then none else some (4 * 2 ^ n)

/-- The smallest data or unified cache line controlled by the PE, in bytes (CTR_EL0.DminLine). -/
def CoreProfile.minDataCacheLineBytes (core : CoreProfile) : Option Nat :=
  (ctrField core 16).map fun n => 4 * 2 ^ n

/-! ## Predicates -/

/-- The register file `r` is one of `c`'s: its MIDR and REVIDR meet the core's ID rows, and the model's feature bits
agree with every row the core DECIDES. -/
def CoreMatches (c : CoreProfile) (r : Regs) : Prop :=
  (∀ b, c.idRegister .midr = some b → b.holds (Register.MIDR_EL1.get r)) ∧
  (∀ b, c.idRegister .revidr = some b → b.holds (Register.REVIDR_EL1.get r)) ∧
  (∀ f v, c.implemented f = some v → IsaWitness.Std.featureAt r f = v)

/-- Per-core chip membership: `r` matches SOME core of the chip (heterogeneous chips: the core decides the rows). -/
def MatchesChip (chip : ChipProfile) (r : Regs) : Prop := ∃ i, CoreMatches (chip.core i) r

/-- The single-table shape: MIDR/REVIDR is one of a list of (midr, revidr) pairs, and the model's feature bits agree
with ONE decided table for the whole chip. Per-core `MatchesChip` is the general notion; an instance relates the two
by proof. -/
def MatchesTable (ids : List (BitVec 64 × BitVec 64)) (decided : Feature → Option Bool) (r : Regs) : Prop :=
  (∃ pe ∈ ids, Register.MIDR_EL1.get r = pe.1 ∧ Register.REVIDR_EL1.get r = pe.2) ∧
  (∀ f v, decided f = some v → IsaWitness.Std.featureAt r f = v)

/-- Derived property: any two cores that both decide a feature agree on it. -/
def Homogeneous (chip : ChipProfile) : Prop :=
  ∀ i j f a b, (chip.core i).implemented f = some a → (chip.core j).implemented f = some b → a = b

/-- Homogeneous chips: a feature decided by one core and matched by any core takes that value. -/
theorem feature_of_homogeneous {chip : ChipProfile} (h : Homogeneous chip) {r : Regs} (m : MatchesChip chip r)
    {i : Fin chip.peCount} {f : Feature} {v : Bool} (dec : (chip.core i).implemented f = some v)
    (decAll : ∀ j, ∃ w, (chip.core j).implemented f = some w) : IsaWitness.Std.featureAt r f = v := by
  obtain ⟨j, -, -, feat⟩ := m
  obtain ⟨w, hw⟩ := decAll j
  rw [feat f w hw]
  exact h j i f w v hw dec

/-- `pa` is in one of the chip's RAM spans. -/
def InRam (chip : ChipProfile) (pa : Nat) : Prop := ∃ s, PhysicalMapEntry.ram s ∈ chip.memoryMap ∧ s.contains pa

/-- `pa` is in one of the chip's device spans, or in the 64 KiB page of a device known only by its base. -/
def ChipDeviceAt (chip : ChipProfile) (pa : Nat) : Prop :=
  (∃ d s, PhysicalMapEntry.mmioSpan d s ∈ chip.memoryMap ∧ s.contains pa) ∨
  (∃ d a, PhysicalMapEntry.mmioBase d a ∈ chip.memoryMap ∧ pa / 0x10000 = a / 0x10000)

/-- The frozen MODEL's device windows (L0 constants): PA[55:16] = `GIC_BASE` or `UART_BASE`. Not a chip fact. -/
def ModelDeviceWindow (pa : Nat) : Prop := pa / 0x10000 = GIC_BASE.toNat ∨ pa / 0x10000 = UART_BASE.toNat

instance (pa : Nat) : Decidable (ModelDeviceWindow pa) := by unfold ModelDeviceWindow; infer_instance

theorem model_windows : GIC_BASE.toNat = 0x2C00 ∧ UART_BASE.toNat = 0x3C00 := ⟨rfl, rfl⟩

/-- Outside the MODEL's device windows, as two separate inequalities. -/
def OutsideModelWindows (pa : Nat) : Prop := pa / 0x10000 ≠ GIC_BASE.toNat ∧ pa / 0x10000 ≠ UART_BASE.toNat

theorem outsideModelWindows_iff (pa : Nat) : OutsideModelWindows pa ↔ ¬ ModelDeviceWindow pa := by
  unfold OutsideModelWindows ModelDeviceWindow; omega

/-- Every PA from `lo` up lies outside both model windows when `lo` is past the UART window. -/
theorem outside_model_windows_of_ge (pa : Nat) (h : 0x3C010000 ≤ pa) : ¬ ModelDeviceWindow pa := by
  unfold ModelDeviceWindow; rw [model_windows.1, model_windows.2]; omega

/-- The chip's RAM never meets the model's device windows. -/
def RamAvoidsModelWindows (chip : ChipProfile) : Prop := ∀ pa, InRam chip pa → ¬ ModelDeviceWindow pa

/-- The chip's RAM never meets the chip's own devices. -/
@[no_expose] def RamAvoidsDevices (chip : ChipProfile) : Prop := ∀ pa, InRam chip pa → ¬ ChipDeviceAt chip pa

/-- A span avoids the model windows when it lies wholly below `GIC_BASE`'s page, between the two windows, or above
the UART window. -/
theorem span_avoids_model_windows (s : ByteSpan)
    (h : s.start + s.bytes ≤ 0x2C000000 ∨ (0x2C010000 ≤ s.start ∧ s.start + s.bytes ≤ 0x3C000000) ∨ 0x3C010000 ≤ s.start)
    (pa : Nat) (hc : s.contains pa) : ¬ ModelDeviceWindow pa := by
  unfold ModelDeviceWindow ByteSpan.contains at *; rw [model_windows.1, model_windows.2]; omega

/-! ## Generic checks of finite physical maps -/

def devRange : PhysicalMapEntry → Option (Nat × Nat)
  | .mmioSpan _ s => some (s.start, s.start + s.bytes)
  | .mmioBase _ a => some (a / 0x10000 * 0x10000, a / 0x10000 * 0x10000 + 0x10000)
  | .ram _ => none

def ChipProfile.ramDisjointDevices (chip : ChipProfile) : Bool :=
  chip.memoryMap.all fun e => match e with
    | .ram s => chip.memoryMap.all fun d => match devRange d with
      | some (lo, hi) => decide (s.start + s.bytes ≤ lo ∨ hi ≤ s.start)
      | none => true
    | _ => true

private theorem devRange_of_dev {chip : ChipProfile} (pa : Nat) (hd : ChipDeviceAt chip pa) :
    ∃ d ∈ chip.memoryMap, ∃ lo hi, devRange d = some (lo, hi) ∧ lo ≤ pa ∧ pa < hi := by
  rcases hd with ⟨dv, s, hm, hc⟩ | ⟨dv, a, hm, hp⟩
  · exact ⟨_, hm, s.start, s.start + s.bytes, rfl, hc.1, hc.2⟩
  · refine ⟨_, hm, a / 0x10000 * 0x10000, a / 0x10000 * 0x10000 + 0x10000, rfl, ?_, ?_⟩ <;> omega

theorem ramAvoidsDevices_of_mapCheck {chip : ChipProfile} (h : chip.ramDisjointDevices = true) :
    RamAvoidsDevices chip := by
  rintro pa ⟨s, hm, hc⟩ hd
  obtain ⟨d, hdm, lo, hi, hr, hlo, hhi⟩ := devRange_of_dev pa hd
  have h1 := List.all_eq_true.mp h _ hm
  simp only at h1
  have h2 := List.all_eq_true.mp h1 _ hdm
  rw [hr] at h2
  simp only [decide_eq_true_eq] at h2
  unfold ByteSpan.contains at hc
  omega

def spanOutsideModel (lo hi : Nat) : Bool :=
  decide ((hi ≤ 0x2C000000 ∨ 0x2C010000 ≤ lo) ∧ (hi ≤ 0x3C000000 ∨ 0x3C010000 ≤ lo))

private theorem outsideModel_of_spanOutside {lo hi pa : Nat} (h : spanOutsideModel lo hi = true)
    (hlo : lo ≤ pa) (hhi : pa < hi) : ¬ ModelDeviceWindow pa := by
  simp only [spanOutsideModel, decide_eq_true_eq] at h
  unfold ModelDeviceWindow
  rw [model_windows.1, model_windows.2]
  omega

def ChipProfile.ramDisjointModel (chip : ChipProfile) : Bool :=
  chip.memoryMap.all fun
    | .ram s => spanOutsideModel s.start (s.start + s.bytes)
    | _ => true

theorem ramAvoidsModelWindows_of_mapCheck {chip : ChipProfile} (h : chip.ramDisjointModel = true) :
    RamAvoidsModelWindows chip := by
  rintro pa ⟨s, hm, hc⟩
  exact outsideModel_of_spanOutside (List.all_eq_true.mp h _ hm) hc.1 hc.2

def ChipProfile.devicesDisjointModel (chip : ChipProfile) : Bool :=
  chip.memoryMap.all fun d => match devRange d with
    | some (lo, hi) => spanOutsideModel lo hi
    | none => true

theorem devices_avoid_model_of_mapCheck {chip : ChipProfile} (h : chip.devicesDisjointModel = true)
    (pa : Nat) (hd : ChipDeviceAt chip pa) : ¬ ModelDeviceWindow pa := by
  obtain ⟨d, hdm, lo, hi, hr, hlo, hhi⟩ := devRange_of_dev pa hd
  have checked := List.all_eq_true.mp h _ hdm
  rw [hr] at checked
  exact outsideModel_of_spanOutside checked hlo hhi

end IsaWitness.Chip
