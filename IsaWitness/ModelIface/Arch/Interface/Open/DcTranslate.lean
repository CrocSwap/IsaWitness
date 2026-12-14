/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Props
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.FormSchema

@[expose] public section
/-!
# DcTranslate OPEN facts (D879, CP2)

v10 `Arch.Translate.Internal.L2.Dc{Scope,Walk,Tail,Loop,Alignment,Perms,Alt,S1,TopFull,TopAddr}`
and `Cycle.Proof.DcVa.{DcNew,DcConstruct,DcZeroScope}` unfold `ArmFull.Functions`
(`AArch64_TranslateAddress`, `AArch64_S1Enabled`, `CreateAccDescDC`, `CreateAccDescIC`,
`CreateAccDescDCZero`, `NewAccDesc`, `GenMPAMcurEL`). A new additive `[F]` class (C2f, C9)
packaging those ModelIface/Arch obligations so `Cycle.Proof.S3V2.DcClosed` proves
`S3V2F.dcLeavesResV2_proved` without unfolding `ArmFull`.
-/

namespace IsaWitness.Std.Translate.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Regime

/-- By-VA maintenance never transfers data. DC ZVA is a non-fetch write. -/
def DcKind (acc : AccessDescriptor) : Prop :=
  acc.read = false ∧
    ((acc.acctype = .AccessType_DC ∧ acc.write = false) ∨
     (acc.acctype = .AccessType_IC ∧ acc.write = false) ∨
     (acc.acctype = .AccessType_DCZero ∧ acc.write = true))

/-- Cache-only scope for the aligned translation requested by the three cache constructors. -/
structure DcScope (s : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Cfg) : Prop where
  cfg : cfgAt s va = some c
  el0 : acc.el = EL0
  nonsecure : acc.ss = SecurityState.SS_NonSecure
  kind : DcKind acc
  plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
    acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false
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

/-- Evidence retained from an aligned cache translation. -/
def DcEvidence (c : Cfg) (m : PhysMem) (acc : AccessDescriptor) (va : BitVec 64)
    (o : Outcome) (up : Option LeafUpdate) : Prop :=
  (∀ lu, up = some lu → ∃ a alt, alt ∈ (translate c m a va).alts ∧ alt.update = some lu) ∧
  (acc.acctype = .AccessType_DCZero → ∀ pa ats ng gp, o = .ok pa ats ng gp →
    ∃ alt ∈ (translate c m (accessOf acc true) va).alts, alt.outcome = o) ∧
  (∀ k l, o = .fault k l → l ≤ 3)

/-- OPEN: ModelIface/Arch facts for EL0 cache-maintenance translation and DC ZVA descriptors. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Translate.DcTranslate.Open : Prop where
  /-- Aligned cache translation (`translateAddress_cache`, v10 `DcTopAddr`). -/
  translateAddress_cache : ∀ {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg},
    DcScope s va acc c → ∀ (size : Int),
      ∃ ad u, AArch64_TranslateAddress va acc true size s = .ok ad u ∧
        ∃ o up, Agrees s va acc c o ad ∧
          u.regs = s.regs ∧ u.mem = applyUpdate c.ee s.mem up ∧ u.tags = s.tags ∧
          DcEvidence c (memOf s) acc va o up ∧
          (∀ k l, o = .fault k l →
            ad.fault.secondstage = false ∧ ad.fault.gpcf.gpf = .GPCF_None)
  /-- `AArch64_S1Enabled` agrees on GPR and cache access types for V1 regimes. -/
  s1Enabled_cache_eq : ∀ {s : State} {r : Regime} {a : AccessDescriptor},
    isV1Regime r = true → DcKind a →
      runVal (AArch64_S1Enabled r a.acctype) s =
      runVal (AArch64_S1Enabled r .AccessType_GPR) s
  /-- `CreateAccDescDC` / `CreateAccDescIC` at EL0 AArch64 produces a plain cache descriptor. -/
  dcConstruct_run : ∀ {u : State} (cr : CacheRecord),
    u.regs.PSTATE.EL = EL0 → noAArch32Above u.regs →
    featureAt u.regs .FEAT_AA64EL0 = true → SecurityEncodingValid u.regs →
    u.regs.PSTATE.nRW = 0#1 →
    featureAt u.regs .FEAT_RME = false → haveEL u.regs EL3 = true →
    _get_SCR_EL3_Type_NS (Register.SCR_EL3.get u.regs) = 1#1 →
      (∃ acc t, CreateAccDescDC cr u = .ok acc t ∧
        t.regs = u.regs ∧ t.mem = u.mem ∧ t.tags = u.tags ∧
        acc.el = EL0 ∧ acc.ss = SecurityState.SS_NonSecure ∧ DcKind acc ∧
        acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
        acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false) ∧
      (∃ acc t, CreateAccDescIC cr u = .ok acc t ∧
        t.regs = u.regs ∧ t.mem = u.mem ∧ t.tags = u.tags ∧
        acc.el = EL0 ∧ acc.ss = SecurityState.SS_NonSecure ∧ DcKind acc ∧
        acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
        acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false)
  /-- `CreateAccDescDCZero false true` at EL0 AArch64 TME-off produces a plain DCZero descriptor. -/
  dcZero_fields : ∀ {r : Regs} {acc : AccessDescriptor} {s0 t0 : State},
    s0.regs = r → CreateAccDescDCZero false true s0 = .ok acc t0 →
    r.PSTATE.EL = EL0 → noAArch32Above r →
    featureAt r .FEAT_AA64EL0 = true → SecurityEncodingValid r →
    r.PSTATE.nRW = 0#1 → featureAt r .FEAT_TME = false →
    featureAt r .FEAT_RME = false → haveEL r EL3 = true →
    _get_SCR_EL3_Type_NS (Register.SCR_EL3.get r) = 1#1 →
      acc.el = EL0 ∧ acc.ss = SecurityState.SS_NonSecure ∧ DcKind acc ∧
      acc.acctype = .AccessType_DCZero ∧
      acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false
  /-- Abstract translation preserves the granule offset (`Translate/Internal/PropsAddr`). -/
  offsetKept : ∀ (c : Cfg) (m : PhysMem) (a : Access) (va : BitVec 64)
    (alt : Alt) (pa : Nat) (attrs : Attrs) (ng gp : Bool),
    alt ∈ (translate c m a va).alts → alt.outcome = .ok pa attrs ng gp →
    pa % 2 ^ granuleBits c.tgx = va.toNat % 2 ^ granuleBits c.tgx
  /-- `Align_bits` rounds down to a multiple of `n` (`Memory/Internal/StoreUnaligned`). -/
  alignBits_toNat_n : ∀ (x : BitVec 64) (n : Nat), 0 < n →
    (Align_bits x n).toNat = x.toNat / n * n
  /-- Upper-40-bit slice inequality (`ArchFacts.Memory.Internal.StoreProof.Facts.slice_ne`). -/
  slice_ne : ∀ (x : BitVec 56) (K : BitVec 40), x.toNat >>> 16 ≠ K.toNat →
    (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb x 55 16) == K) = false

end IsaWitness.Std.Translate.Proof
