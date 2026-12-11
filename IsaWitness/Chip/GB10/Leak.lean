/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak
public import IsaWitness.Chip.GB10
public import IsaWitness.Chip.GB10.ReleaseWalkControls
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.Translate
import IsaWitness.Chip.GB10.OffWitness
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly

public section

/-!
# GB10 instance of the C6 L1/L2 statements

* `gb10Geometry`: line-granular cache geometry from the GB10 profile. The profile proves a 64-byte minimum data
  line on every core (`cacheAndExclusiveGranules`); real lines are at least that, so 64-byte granularity is
  conservative. The set count is not in the profile (UNMEASURED); the model observer uses line identity,
  which is finer than any real set mapping.
* `gb10GeometryAt`: the per-core form for C6-CACHE, indexed by `Fin gb10.peCount`.
* `gb10WalkLeakDetermined`: C6-WALK under the measured release walk controls, with a non-vacuity witness.
* FEAT_HAFDBS is `some true` in the GB10 feature data and the release controls set TCR_EL2.HA = HD = 1; the
  ratified L5-B premise `HwFlagUpdatesArch` covers those AF/DBM leaf updates.
-/

namespace IsaWitness.Chip.GB10.Leak

open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std IsaWitness.Std.Leak IsaWitness.Chip.GB10

set_option autoImplicit false

/-- GB10 cache geometry: 64-byte model line identity. Physical set selection needs its own source. -/
def gb10Geometry : IsaWitness.Std.Leak.CacheGeometry where
  lineBits := 6
  setOf pa := pa >>> 6
  line_only pa := by simp [Nat.shiftLeft_shiftRight]

/-- The geometry's line size is the profile's minimum data line, on every core. -/
theorem gb10Geometry_line (i : Fin gb10.peCount) :
    (gb10.core i).minDataCacheLineBytes = some (2 ^ gb10Geometry.lineBits) := by
  rw [(cacheAndExclusiveGranules i).2]
  rfl

/-- GB10 per-core geometry for C6-CACHE, indexed like `gb10CoreView.Core = Fin gb10.peCount`. The profile proves
a 64-byte minimum data line on every core, X925 and A725 alike (`cacheAndExclusiveGranules`), so each core uses the
64-byte line identity. Per-core set counts and the set hash are not in the profile (UNMEASURED); line identity is
finer than any real set mapping, hence conservative. -/
def gb10GeometryAt (_pe : Fin gb10.peCount) : IsaWitness.Std.Leak.CacheGeometry := gb10Geometry

/-- Each core's geometry has that core's profiled minimum data line. -/
theorem gb10GeometryAt_line (pe : Fin gb10.peCount) :
    (gb10.core pe).minDataCacheLineBytes = some (2 ^ (gb10GeometryAt pe).lineBits) :=
  gb10Geometry_line pe

/-- The GB10 instance of C6-WALK: the release path under the measured GB10 walk controls. -/
def gb10WalkLeakDetermined : Prop := WalkLeakDetermined ReleaseWalkControls

/-- Non-vacuity of the chip-side hypotheses: the measured GB10 witness state satisfies the release walk controls
with RME off. TLB modelling off is the accepted L5 deployment input (CLOSURE row C6-QUIET), not a register value of
the profile, so it is not part of this witness. -/
theorem gb10WalkRelease_inhabited :
    ∃ s : State, ReleaseWalkControls s ∧ featureAt s.regs .FEAT_RME = false :=
  ⟨vheWitness (-1), gb10_release_walkControls_of_off (vheWitnessShape (-1))
    vheWitness_userCtx ⟨by decide +kernel, by decide +kernel, (vheWitnessShape (-1)).nonSecure⟩ vheWitness_off,
    IsaWitness.Chip.featureAt_of_commonFeature
      (IsaWitness.Chip.matchesChip_of_full (vheWitnessMatches (-1)).full) (by decide)⟩

/-- C6-WALK for GB10: under the measured release walk controls (EL2&0 host regime for EL0, MDSCR_EL1.MDE = 0,
EDSCR.HDE = 0), with TLB modelling and RME off, the EL0 translate path is determined by the low state
(`walkLeak_of_releaseControls`). -/
theorem gb10_walkLeakDetermined : gb10WalkLeakDetermined :=
  walkLeak_of_releaseControls ReleaseWalkControls fun _ h => ⟨h.hostRegime, h.debugQuiet⟩


end IsaWitness.Chip.GB10.Leak
