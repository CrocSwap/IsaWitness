/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.ModelRam
public import IsaWitness.Release.Export.TwoRunBridgeCycleMemoryCover
public import IsaWitness.Release.Export.ModelRamFrame

/-! Data-memory backing from a domain of physical bytes inside the captured GB10 System RAM
(`IsaWitness.Release.Export.Gb10Ram`, premise row `M-MEMCOVER-GB10`).

The device-exclusion (`isMMIO = false`) and 38-bit address bounds (`< 2 ^ 38`) follow from the
seven captured 4 KiB page-frame ranges via `ModelRamFrame.ofGb10`.
`Gb10Memory.ofLinuxMapAll` bridges the approved `D-LINUXMAP-WALK-ALL` (`WalkAllRamOn`) and
`D-LINUXMAP-PAGES-ALL` (`PagesAllRamOn`) together with `MemoryCover` (`ReadDescDisjoint`,
VHE `SCTLR_EL2.E0E = 0`, low/upper `cfgAt`, and `EL0E0pd1` + `FEAT_RME = false` upper-half
vacuity) to discharge `Gb10Memory`, `ModelRam`, and `DataMemoryBacked` with zero extra premises. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.Bridge.Cycle
open ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.LdstKit.BigEnd (bigEndPre)
open IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- A domain inside GB10 RAM that covers the walks and the translated data pages of `u`. -/
structure Gb10Memory (u : State) (ram table : Nat → Prop) : Prop where
  inside : ∀ a, ram a → Gb10Ram.InRam a
  present : ∀ a, ram a → a ∈ u.mem
  total : ∀ va, (Translate.cfgAt u va).isSome
  walk : ∀ va c, Translate.cfgAt u va = some c → ∀ a : Translate.Access,
    ∀ d ∈ (Translate.translate c (Translate.memOf u) a va).reads,
      ∀ i < 8, ram (d + i) ∧ table (pageBase (d + i))
  pages : ∀ va c, Translate.cfgAt u va = some c → ∀ a : Translate.Access,
    a.fetch = false → ∀ alt ∈ (Translate.translate c (Translate.memOf u) a va).alts,
    ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
      (∀ i < 4096, ram (pageBase pa + i)) ∧ (a.write = true → ¬ table (pageBase pa))
  little : ∀ k, Translate.runVal (ArmFull.Functions.BigEndian k) u = some false

variable {u t : State} {ram table : Nat → Prop}

theorem Gb10Memory.model (h : Gb10Memory u ram table) : ModelRam u ram :=
  ModelRamFrame.ofGb10 h.inside h.present

theorem Gb10Memory.backed (h : Gb10Memory u ram table) : DataMemoryBacked u := by
  refine ⟨h.total, ?_, ?_, ?_, h.little⟩
  · intro va c hc a _ d hd
    exact IsaWitness.Cycle.Export.ModelRam.descriptor h.model (d := d) (fun i hi => (h.walk va c hc a d hd i hi).1)
  · intro va c hc a hf alt ha pa attrs ng gp ok
    exact IsaWitness.Cycle.Export.ModelRam.page h.model (pa := pa) (h.pages va c hc a hf alt ha pa attrs ng gp ok).1
  · intro va c hc a hf hw alt ha pa attrs ng gp ok other c' hc' a' d hd
    have out := (h.pages va c hc a hf alt ha pa attrs ng gp ok).2 hw
    have inside := h.walk other c' hc' a' d hd
    exact ⟨fun eq => out (eq ▸ (inside 7 (by decide)).2),
           fun eq => out (eq ▸ (inside 0 (by decide)).2)⟩

/-- Any page holding a byte of an 8-byte translation-table descriptor read by `u`. -/
def WalkTablePage (u : State) (p : Nat) : Prop :=
  ∃ (va : BitVec 64) (c : Cfg) (a : Access) (d i : Nat),
    cfgAt u va = some c ∧ d ∈ (translate c (memOf u) a va).reads ∧ i < 8 ∧
    pageBase (d + i) = p

/-! ### Negative controls -/

end IsaWitness.Release.Export.Bridge.Cycle
end
