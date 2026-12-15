/- SPDX-License-Identifier: Apache-2.0 -/
module
/-!
# Architectural Variant Configuration for Armv8/v9 Axiomatic Memory Model (M1)

Captures the `herd7` `-variant` / architectural feature flags referenced by
`aarch64.cat`, `aarch64hwreqs.cat`, and `aarch64util.cat` (herdtools7 7.59,
commit `6a13e0317d`), together with the EL0 default and GB10 EL0 presets.
-/
namespace IsaWitness.Std.MemModel

set_option autoImplicit false
@[expose] public section

/-- Architectural and `herd7` variant flags parameterized by `Consistent`. -/
structure Variant where
  /-- Mixed-size memory accesses (`-variant mixed`, M3). -/
  mixed : Bool := false
  /-- FEAT_LSE (Large System Extensions: atomic RMW instructions). -/
  lse : Bool := false
  /-- FEAT_LSE2 (single-copy atomicity for 16-byte aligned accesses). -/
  lse2 : Bool := false
  /-- FEAT_LRCPC (LDAPR acquire-PC loads, `Q` events). -/
  lrcpc : Bool := false
  /-- FEAT_LRCPC2 (LDAPUR/STLUR unscaled acquire-PC/release). -/
  lrcpc2 : Bool := false
  /-- FEAT_MTE (`-variant memtag`; false at EL0 on GB10). -/
  memtag : Bool := false
  /-- Virtual memory / translation tables (`-variant vmsa`; false for EL0 core). -/
  vmsa : Bool := false
  /-- Instruction fetch (`-variant ifetch`; false for EL0 core). -/
  ifetch : Bool := false
  /-- FEAT_ETS2 (`"ETS2"` in `aarch64hwreqs.cat:69,149`). -/
  ets2 : Bool := false
  /-- FEAT_ETS3 (`"ETS3"` in `aarch64hwreqs.cat:69,152,155`). -/
  ets3 : Bool := false
  /-- FEAT_ExS (`"ExS"` in `aarch64hwreqs.cat:76-77`). -/
  exs : Bool := false
  /-- SCTLR.EIS (`"EIS"` in `aarch64hwreqs.cat:76`). -/
  eis : Bool := false
  /-- SCTLR.EOS (`"EOS"` in `aarch64hwreqs.cat:77`). -/
  eos : Bool := false
  /-- CTR_EL0.DIC (`"DIC"` in `aarch64.cat:86,136-138`). -/
  dic : Bool := false
  /-- CTR_EL0.IDC (`"IDC"` in `aarch64.cat:136-138`). -/
  idc : Bool := false
  deriving DecidableEq, Repr

/-- Standard EL0 default configuration (no VMSA, no ifetch, no MTE). -/
def Variant.el0Default : Variant := {}

/-- GB10 EL0 feature profile (from GB10 cpuinfo: LSE, LSE2, LRCPC, LRCPC2; no MTE at EL0). -/
def Variant.gb10EL0 : Variant :=
  { lse := true
  , lse2 := true
  , lrcpc := true
  , lrcpc2 := true
  , memtag := false
  , vmsa := false
  , ifetch := false
  }

/-- GB10 EL0 with mixed-size enabled. -/
def Variant.gb10EL0Mixed : Variant :=
  { Variant.gb10EL0 with mixed := true }


/-- Standard EL0 default configuration with mixed-size enabled. -/
def Variant.el0Mixed : Variant :=
  { Variant.el0Default with mixed := true }

/-- L1 admissibility predicate for EL0 architectural variant configurations (D1629). -/
def Variant.Admissible (v : Variant) : Prop :=
  (v.lrcpc2 = true → v.lrcpc = true) ∧
  (v.lse2 = true → v.lse = true) ∧
  (v.ets3 = true → v.ets2 = true) ∧
  v.vmsa = false ∧ v.ifetch = false

/-- Generic L1 chip memory-model configuration record (D1629/D1631, chip-agnostic). -/
structure ChipMemConfig where
  variant : Variant
  admissible : Variant.Admissible variant

-- DEPRECATION NOTE (D1631): `Variant.gb10EL0` and `Variant.gb10EL0Mixed` above are
-- deprecated with zero remaining uses on `main`, and scheduled for deletion in the next
-- C2f signed-diff batch (tracked in `docs/memmodel/GB10-C2-LEDGER.md`).

end
end IsaWitness.Std.MemModel
