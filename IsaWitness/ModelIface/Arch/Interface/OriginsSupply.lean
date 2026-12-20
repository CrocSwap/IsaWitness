/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.Equiv

@[expose] public noncomputable section
/-!
# D2758 (`ModelIface/Arch/Interface/OriginsSupply.lean`): Foundational translation supply interface

Pure statement interface (zero proofs, foundational `Interface` module) allowing `memmodel-bridge`
(`WalkDisj/Origins/*`) to consume the `modeliface-arch` stage-1 translation proofs (`TranslateEquivV2`,
`SveNfTranslate`, `DcTagTranslate`) without cross-namespace internal/export imports (rwcheck C2/C7/C8).
Instantiated in `IsaWitness.ModelIface.Arch.Export.OriginsSupply` and wired in `Release`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Translate

namespace IsaWitness.ModelIface.Arch.Interface.OriginsSupply
set_option autoImplicit false

/-- In-scope EL0 stage-1 translation access kinds (GPR, IFETCH, ASIMD, SVE). -/
def SupplyTranslateKind (k : AccessType) : Prop :=
  k = .AccessType_GPR ∨ k = .AccessType_IFETCH ∨ k = .AccessType_ASIMD ∨ k = .AccessType_SVE

/-- `InScopeV2` without `nonfault = false ∧ firstfault = false` (covers GPR, IFETCH, ASIMD, SVE,
and SVE LDNF1/LDFF1). -/
structure SupplyScopeNF (s : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Cfg) : Prop where
  cfg : cfgAt s va = some c
  el0 : acc.el = EL0
  nonsecure : acc.ss = SecurityState.SS_NonSecure
  kind : SupplyTranslateKind acc.acctype
  plain : acc.transactional = false ∧ acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false
  s1on : runVal (AArch64_S1Enabled c.regime acc.acctype) s = some true
  execEL0 : s.regs.PSTATE.EL = 0#2
  aarch64 : s.regs.PSTATE.nRW = 0#1
  aa64el0 : featureAt s.regs .FEAT_AA64EL0 = true
  noA32 : featureAt s.regs .FEAT_AA32EL1 = false ∧ featureAt s.regs .FEAT_AA32EL2 = false ∧
    featureAt s.regs .FEAT_AA32EL3 = false
  curSS : runVal (CurrentSecurityState ()) s = some acc.ss
  noSPE : Register.SPESampleInFlight.get s.regs = false
  debugQuiet : (∃ g, runVal (AArch64_GenerateDebugExceptions ()) s = some g ∧
      (g = false ∨ _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)) ∧
    runVal (HaltOnBreakpointOrWatchpoint ()) s = some false
  descMem : ∀ a ∈ (translate c (memOf s) (accessOf acc true) va).reads, ∀ i < 8,
    (s.mem.get? (a + i)).isSome ∧ (a + i) >>> 16 ≠ GIC_BASE.toNat ∧
    (a + i) >>> 16 ≠ UART_BASE.toNat

/-- Cache-maintenance / `DC ZVA` access kind (`DC`, `IC`, `DCZero`). -/
def SupplyDcKind (acc : AccessDescriptor) : Prop :=
  acc.read = false ∧
  ((acc.acctype = .AccessType_DC ∧ acc.write = false) ∨
   (acc.acctype = .AccessType_IC ∧ acc.write = false) ∨
   (acc.acctype = .AccessType_DCZero ∧ acc.write = true))

/-- EL0 cache-maintenance & `DCZero` translation scope with arbitrary `acc.tagaccess` (covers both
`FEAT_MTE = true` and `false`, zero `noMTE`). -/
structure SupplyDcScopeTag (s : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Cfg) : Prop where
  cfg : cfgAt s va = some c
  el0 : acc.el = EL0
  nonsecure : acc.ss = SecurityState.SS_NonSecure
  kind : SupplyDcKind acc
  plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
    acc.ls64 = false ∧ acc.a32lsmd = false
  s1on : runVal (AArch64_S1Enabled c.regime acc.acctype) s = some true
  execEL0 : s.regs.PSTATE.EL = 0#2
  aarch64 : s.regs.PSTATE.nRW = 0#1
  aa64el0 : featureAt s.regs .FEAT_AA64EL0 = true
  noA32 : featureAt s.regs .FEAT_AA32EL1 = false ∧ featureAt s.regs .FEAT_AA32EL2 = false ∧
    featureAt s.regs .FEAT_AA32EL3 = false
  curSS : runVal (CurrentSecurityState ()) s = some acc.ss
  noSPE : Register.SPESampleInFlight.get s.regs = false
  debugQuiet : (∃ g, runVal (AArch64_GenerateDebugExceptions ()) s = some g ∧
      (g = false ∨ _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)) ∧
    runVal (HaltOnBreakpointOrWatchpoint ()) s = some false
  descMem : ∀ a ∈ (translate c (memOf s) (accessOf acc true) va).reads, ∀ i < 8,
    (s.mem.get? (a + i)).isSome ∧ (a + i) >>> 16 ≠ GIC_BASE.toNat ∧
    (a + i) >>> 16 ≠ UART_BASE.toNat

/-- Evidence accompanying a `SupplyDcScopeTag` translation result. -/
def SupplyDcTagEvidence (c : Cfg) (m : PhysMem) (acc : AccessDescriptor) (va : BitVec 64)
    (o : Translate.Outcome) (u : Option LeafUpdate) : Prop :=
  (acc.acctype = .AccessType_DCZero → ∀ pa ats ng gp, o = .ok pa ats ng gp →
    ∃ alt, alt ∈ (translate c m (accessOf acc true) va).alts ∧ alt.outcome = o ∧ alt.update = u) ∧
  (∀ k l, o = .fault k l → l ≤ 3)

/-- Statement of `TranslateEquivV2` over `SupplyScopeNF` + `nonfault = false ∧ firstfault = false`. -/
def SupplyTranslateEquiv : Prop :=
  ∀ (s : State) (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (size : Int) (c : Cfg),
    SupplyScopeNF s va acc c →
    acc.nonfault = false → acc.firstfault = false →
    ∃ ad u,
      AArch64_TranslateAddress va acc aligned size s = .ok ad u ∧
      let R := translate c (memOf s) (accessOf acc aligned) va
      ∃ alt ∈ R.alts,
        Agrees s va acc c alt.outcome ad ∧
        RegsAfter acc R s u ∧
        u.mem = applyUpdate c.ee s.mem alt.update ∧
        ∃ evs, u.events.toList = s.events.toList ++ evs ∧
          memAccesses evs = accessesOf R alt.update ∧
        u.choiceState = s.choiceState ∧ u.cycleCount = s.cycleCount ∧
        u.sailOutput = s.sailOutput

/-- Statement of `SveNfTranslate` over `SupplyScopeNF` (including SVE LDNF1/LDFF1 early NFD fault). -/
def SupplySveNfTranslate : Prop :=
  ∀ (s : State) (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (size : Int) (c : Cfg),
    SupplyScopeNF s va acc c →
    ∃ ad u,
      AArch64_TranslateAddress va acc aligned size s = .ok ad u ∧
      ((IsFault ad = true ∧ u.regs = s.regs ∧ u.mem = s.mem ∧
        ∃ evs, u.events.toList = s.events.toList ++ evs ∧ memAccesses evs = []) ∨
       (let R := translate c (memOf s) (accessOf acc aligned) va
        ∃ alt ∈ R.alts,
          Agrees s va acc c alt.outcome ad ∧
          RegsAfter acc R s u ∧
          u.mem = applyUpdate c.ee s.mem alt.update ∧
          ∃ evs, u.events.toList = s.events.toList ++ evs ∧
            memAccesses evs = accessesOf R alt.update))

/-- Statement of `DcTagTranslate` over `SupplyDcScopeTag` (`DC`, `IC`, `DCZero` with any `tagaccess`,
handling both `FEAT_MTE = true` and `false`). -/
def SupplyDcTagTranslate : Prop :=
  ∀ (s : State) (va : BitVec 64) (acc : AccessDescriptor) (size : Int) (c : Cfg),
    SupplyDcScopeTag s va acc c →
    ∃ ad u,
      AArch64_TranslateAddress va acc true size s = .ok ad u ∧
      let R := translate c (memOf s) (accessOf acc true) va
      ∃ o up evs,
        Agrees s va acc c o ad ∧
        u.regs = s.regs ∧
        u.mem = applyUpdate c.ee s.mem up ∧
        u.events.toList = s.events.toList ++ evs ∧
        memAccesses evs = accessesOf R up ∧
        SupplyDcTagEvidence c (memOf s) acc va o up ∧
        (∀ lu, up = some lu → lu.addr ∈ R.reads)

/-- Evidence accompanying a `SupplyDcScopeTag` (`tagaccess = false`) translation result
(matches `UserCacheWalkUpdate.DcEvidence`). -/
def SupplyDcEvidence (c : Cfg) (m : PhysMem) (acc : AccessDescriptor) (va : BitVec 64)
    (o : Translate.Outcome) (u : Option LeafUpdate) : Prop :=
  (∀ lu, u = some lu → ∃ ac alt, alt ∈ (translate c m ac va).alts ∧ alt.update = some lu) ∧
  (acc.acctype = .AccessType_DCZero → ∀ pa ats ng gp, o = .ok pa ats ng gp →
    ∃ alt ∈ (translate c m (accessOf acc true) va).alts, alt.outcome = o) ∧
  (∀ k l, o = .fault k l → l ≤ 3)

/-- Statement of `UserCacheWalkUpdate.cache_walk_update_logged` over `SupplyDcScopeTag` + `tagaccess = false`. -/
def SupplyDcTranslate : Prop :=
  ∀ (s : State) (va : BitVec 64) (acc : AccessDescriptor) (size : Int) (c : Cfg),
    SupplyDcScopeTag s va acc c → acc.tagaccess = false →
    ∃ ad u,
      AArch64_TranslateAddress va acc true size s = .ok ad u ∧
      let R := translate c (memOf s) (accessOf acc true) va
      ∃ o up evs,
        Agrees s va acc c o ad ∧
        u.regs = s.regs ∧
        u.mem = applyUpdate c.ee s.mem up ∧
        u.events.toList = s.events.toList ++ evs ∧
        memAccesses evs = accessesOf R up ∧
        SupplyDcEvidence c (memOf s) acc va o up ∧
        (∀ lu, up = some lu → lu.addr ∈ R.reads)

/-- EL0 `GPR` translation scope with arbitrary `acc.tagaccess` (covers MTE `LDG`/`STG`/`STZG`/`ST2G`/`STZ2G`/`STGP`). -/
structure SupplyGprTagScope (s : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Cfg) : Prop where
  cfg : cfgAt s va = some c
  el0 : acc.el = EL0
  nonsecure : acc.ss = SecurityState.SS_NonSecure
  kind : acc.acctype = .AccessType_GPR
  plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
    acc.ls64 = false ∧ acc.a32lsmd = false
  s1on : runVal (AArch64_S1Enabled c.regime acc.acctype) s = some true
  execEL0 : s.regs.PSTATE.EL = 0#2
  aarch64 : s.regs.PSTATE.nRW = 0#1
  aa64el0 : featureAt s.regs .FEAT_AA64EL0 = true
  noA32 : featureAt s.regs .FEAT_AA32EL1 = false ∧ featureAt s.regs .FEAT_AA32EL2 = false ∧
    featureAt s.regs .FEAT_AA32EL3 = false
  curSS : runVal (CurrentSecurityState ()) s = some acc.ss
  noSPE : Register.SPESampleInFlight.get s.regs = false
  debugQuiet : (∃ g, runVal (AArch64_GenerateDebugExceptions ()) s = some g ∧
      (g = false ∨ _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)) ∧
    runVal (HaltOnBreakpointOrWatchpoint ()) s = some false
  descMem : ∀ a ∈ (translate c (memOf s) (accessOf acc true) va).reads, ∀ i < 8,
    (s.mem.get? (a + i)).isSome ∧ (a + i) >>> 16 ≠ GIC_BASE.toNat ∧
    (a + i) >>> 16 ≠ UART_BASE.toNat

/-- Evidence accompanying a `SupplyGprTagScope` translation result. -/
def SupplyGprTagEvidence (c : Cfg) (m : PhysMem) (acc : AccessDescriptor) (va : BitVec 64)
    (o : Translate.Outcome) (u : Option LeafUpdate) : Prop :=
  (∀ pa ats ng gp, o = .ok pa ats ng gp →
    ∃ alt, alt ∈ (translate c m (accessOf acc true) va).alts ∧ alt.outcome = o ∧ alt.update = u) ∧
  (∀ k l, o = .fault k l → l ≤ 3) ∧
  (∀ lu, u = some lu → ∃ ac alt, alt ∈ (translate c m ac va).alts ∧ alt.update = some lu)

/-- Statement of `GprTagTranslate` over `SupplyGprTagScope` (`GPR` with arbitrary `tagaccess`, aligned). -/
def SupplyGprTagTranslate : Prop :=
  ∀ (s : State) (va : BitVec 64) (acc : AccessDescriptor) (size : Int) (c : Cfg),
    SupplyGprTagScope s va acc c →
    ∃ ad u,
      AArch64_TranslateAddress va acc true size s = .ok ad u ∧
      let R := translate c (memOf s) (accessOf acc true) va
      ∃ o up evs,
        Agrees s va acc c o ad ∧
        u.regs = s.regs ∧
        u.mem = applyUpdate c.ee s.mem up ∧
        u.events.toList = s.events.toList ++ evs ∧
        memAccesses evs = accessesOf R up ∧
        SupplyGprTagEvidence c (memOf s) acc va o up ∧
        (∀ lu, up = some lu → lu.addr ∈ R.reads)

/-- Bundled translation-supply Prop for `memmodel-bridge` (`OEL0S := OriginsSupply ∧ OEL0`). -/
def OriginsSupply : Prop :=
  SupplyTranslateEquiv ∧ SupplySveNfTranslate ∧ SupplyDcTagTranslate ∧ SupplyDcTranslate ∧
    SupplyGprTagTranslate

end IsaWitness.ModelIface.Arch.Interface.OriginsSupply
