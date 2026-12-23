/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.HostRegime

@[expose] public noncomputable section

/-!
# Readiness atoms from the model-error census

Configuration predicates whose failure makes the model reach a model-internal error on a user path.
Each one is a predicate on implementation parameters, feature bits and ID-register fields only, true
on every architecturally legal implementation, and discharged per chip. The census
(`census/model-error-classes.tsv`, class `ATOM`) lists the model sites each predicate closes;
`census/readiness-atoms.tsv` carries the full list, including the encoding atoms on translation and
memory-attribute controls that are stated there and added here as their consumers need them.

* `DebugResourcesWellFormed`: `C27cEnsureDebugConfig` (run on every cycle through the breakpoint
  queries) asserts the breakpoint, watchpoint and context-aware breakpoint counts after lazily
  drawing any count still `-1`.
* `PmuCountersWellFormed`: `CountPMUEvents` and `PMUOverflowCondition` (every cycle) assume at most
  31 event counters.
* `PAMaxWellFormed`: `AArch64.PAMax` asserts one of the architected physical address sizes.
* `ZeroBlockWellFormed`: `DC ZVA` asserts the `DCZID_EL0.BS` block size bounds.
* `BrbeRecordsWellFormed`: `GetBRBENumRecords` asserts an architected `BRBIDR0_EL1.NUMREC`.
* `RmeDependencies`: the granule-protection fault path asserts the features FEAT_RME requires.
-/

open IsaWitness.ModelIface.Model
namespace IsaWitness.Std
open IsaWitness.ModelIface
set_option autoImplicit false
set_option autoImplicit false

/-- The breakpoint/watchpoint count limit the model uses: 64 with FEAT_Debugv8p9 and no AArch32 EL1,
else 16. -/
def debugCountLimit (r : Regs) : Int :=
  if featureAt r .FEAT_Debugv8p9 && !featureAt r .FEAT_AA32EL1 then 64 else 16

/-- A breakpoint or watchpoint count is either not yet chosen (`-1`, drawn in `[2, limit]` on first
use) or in `[2, limit]`. -/
def DebugCountOk (limit n : Int) : Prop := n = -1 ∨ (2 ≤ n ∧ n ≤ limit)

/-- Debug resource counts accepted by `C27cEnsureDebugConfig`. The context-aware count is bounded by
the breakpoint count; when that is still unchosen, by 2, the smallest value the draw can give. -/
def DebugResourcesWellFormed (r : Regs) : Prop :=
  let lim := debugCountLimit r
  let nb := Register.NUM_BREAKPOINTS.get r
  let nc := Register.__num_ctx_breakpoints.get r
  DebugCountOk lim nb ∧ DebugCountOk lim (Register.NUM_WATCHPOINTS.get r) ∧
    (nc = -1 ∨ (1 ≤ nc ∧ nc ≤ (if nb = -1 then 2 else nb)))

/-- At most 31 PMU event counters (`ImpDefInt "Number of event counters"` reads `NUM_PMU_COUNTERS`).
-/
def PmuCountersWellFormed (r : Regs) : Prop :=
  0 ≤ Register.NUM_PMU_COUNTERS.get r ∧ Register.NUM_PMU_COUNTERS.get r ≤ 31

/-- `ImpDefInt "Maximum Physical Address Size"` reads `__supported_pa_size`. -/
def PAMaxWellFormed (r : Regs) : Prop :=
  Register.__supported_pa_size.get r ∈ ([32, 36, 40, 42, 44, 48, 52, 56] : List Int)

/-- `DC ZVA` block size: `4 * 2 ^ DCZID_EL0.BS` bytes, at most `MAX_ZERO_BLOCK_SIZE`, and with
FEAT_MTE2 at least `TAG_GRANULE`. -/
def ZeroBlockWellFormed (r : Regs) : Prop :=
  let size := 4 * 2 ^ (_get_DCZID_EL0_Type_BS (Register.DCZID_EL0.get r)).toNat
  size ≤ MAX_ZERO_BLOCK_SIZE ∧ (featureAt r .FEAT_MTE2 = true → TAG_GRANULE ≤ size)

/-- With FEAT_BRBE, `BRBIDR0_EL1.NUMREC` is one of the architected record counts. -/
def BrbeRecordsWellFormed (r : Regs) : Prop :=
  featureAt r .FEAT_BRBE = true →
    (_get_BRBIDR0_EL1_Type_NUMREC (Register.BRBIDR0_EL1.get r)) ∈ ([0x08#8, 0x10#8, 0x20#8, 0x40#8]
        : List (BitVec 8))

/-- FEAT_RME requires FEAT_LSE, FEAT_HAFDBS, FEAT_DoubleFault and FEAT_SEL2. -/
def RmeDependencies (r : Regs) : Prop :=
  featureAt r .FEAT_RME = true →
    featureAt r .FEAT_LSE = true ∧ featureAt r .FEAT_HAFDBS = true ∧ featureAt r .FEAT_DoubleFault =
        true ∧
      featureAt r .FEAT_SEL2 = true

/-! ## Encoding atoms

Register fields whose reserved or feature-gated encodings make a translation-path model function
stop with a model error. Each is a register/feature predicate; all hold on the all-features-off,
all-zero register file. -/

/-- Byte `i` of a 64-bit register (a MAIR attribute field). -/
def mairByte (v : BitVec 64) (i : Nat) : BitVec 8 := (v >>> (8 * i)).setWidth 8

/-- (v2.4) The walk-control feature dependencies the translation asserts need. The model reads `DS`
only with FEAT_LPA2, `D128` only with FEAT_D128 and `MTX` only with FEAT_MTE4 (otherwise it uses 0),
so no register field is constrained, whatever HCR_EL2.E2H selects. What remains is two feature
combinations the model rejects: a 128-bit-descriptor walk starting at level -1 asserts FEAT_LPA2
(`EncodeLDFSC`), and with MTX in use the pointer authentication code asserts FEAT_PAuth2 (`AddPAC`,
`Auth`). -/
def Res0WalkWellFormed (r : Regs) : Prop :=
  (featureAt r .FEAT_D128 = true → featureAt r .FEAT_LPA2 = true) ∧
  (featureAt r .FEAT_MTE4 = true → featureAt r .FEAT_PAuth = true → featureAt r .FEAT_PAuth2 = true)

/-- One MAIR attribute byte uses only encodings of implemented features: `0x40`/`0xA0` (XS) need
FEAT_XS, `0xF0` (Tagged) needs FEAT_MTE2. (`S1DecodeMemAttrs` asserts.) -/
def MairByteOk (r : Regs) (b : BitVec 8) : Prop :=
  ((b = 0x40#8 ∨ b = 0xA0#8) → featureAt r .FEAT_XS = true) ∧ (b = 0xF0#8 → featureAt r .FEAT_MTE2 =
      true)

/-- Every attribute byte of the MAIR register that translates EL0 addresses is `MairByteOk`. That is
MAIR_EL2 when EL0 is in the EL2&0 host regime (`host0R`, i.e. FEAT_VHE, EL2 enabled,
HCR_EL2.{E2H,TGE} = 11), and MAIR_EL1 otherwise. The other MAIR registers may hold any value: in the
host regime MAIR_EL1 belongs to guests, and MAIR_EL3 belongs to firmware. -/
def MairEncodingsWellFormed (r : Regs) : Prop :=
  ∀ i < 8, MairByteOk r (mairByte
    (if Leak.WalkRegime.host0R r then Register.MAIR_EL2.get r else Register.MAIR_EL1.get r) i)

/-- `MairEncodingsWellFormed` depends only on the registers listed here. -/
theorem MairEncodingsWellFormed.congr {r r' : Regs} (h : MairEncodingsWellFormed r)
    (hf : r'.FeatureImpl = r.FeatureImpl)
    (hscr3 : r'.bank_BitVec_64 .SCR_EL3 = r.bank_BitVec_64 .SCR_EL3)
    (hhcr : r'.bank_BitVec_64 .HCR_EL2 = r.bank_BitVec_64 .HCR_EL2)
    (hscr : r'.bank_BitVec_32 .SCR = r.bank_BitVec_32 .SCR)
    (hmair1 : r'.bank_BitVec_64 .MAIR_EL1 = r.bank_BitVec_64 .MAIR_EL1)
    (hmair2 : r'.bank_BitVec_64 .MAIR_EL2 = r.bank_BitVec_64 .MAIR_EL2) :
    MairEncodingsWellFormed r' := by
  have hfa : ∀ f, featureAt r' f = featureAt r f := fun f => by simp only [featureAt, hf]
  have h1 : Register.MAIR_EL1.get r' = Register.MAIR_EL1.get r := hmair1
  have h2 : Register.MAIR_EL2.get r' = Register.MAIR_EL2.get r := hmair2
  have h0 := Leak.WalkRegime.host0R_congr hf hscr3 hhcr hscr
  unfold MairEncodingsWellFormed MairByteOk at h ⊢
  simpa only [hfa, h0, h1, h2] using h

/-- With FEAT_RME and granule protection on, GPCCR_EL3 holds defined encodings: PPS ≠ 0b111, PGS ≠
0b11, L0GPTSZ ∈ {0, 4, 6, 9}. (`DecodePPS`/`DecodePGS`/`GPTL0Size` reserved arms; the
`GPTWalk`/`GPTLevel*Index` bounds follow arithmetically from these.) -/
def GptConfigWellFormed (r : Regs) : Prop :=
  let g := Register.GPCCR_EL3.get r
  featureAt r .FEAT_RME = true → _get_GPCCR_EL3_Type_GPC g = 1#1 →
    (_get_GPCCR_EL3_Type_PPS g).setWidth 3 ≠ 0b111#3 ∧ _get_GPCCR_EL3_Type_PGS g ≠ 0b11#2 ∧
      (_get_GPCCR_EL3_Type_L0GPTSZ g).setWidth 4 ∈ ([0#4, 4#4, 6#4, 9#4] : List (BitVec 4))

/-- A Realm security state below EL3 has EL2: FEAT_RME implies AArch64 EL2. (`AArch64_FullTranslate`
assert `ss = Realm → EL2Enabled`; in Realm SCR_EL3.NS = 1, so EL2Enabled reduces to HaveEL EL2.) -/
def RealmEL2 (r : Regs) : Prop := featureAt r .FEAT_RME = true → featureAt r .FEAT_AA64EL2 = true

/-- The encoding atoms, together. -/
structure EncodingReady (r : Regs) : Prop where
  res0Walk : Res0WalkWellFormed r
  mairEncodings : MairEncodingsWellFormed r
  gptConfig : GptConfigWellFormed r
  realmEL2 : RealmEL2 r

/-- The census atoms stated here, together. -/
structure CensusReady (r : Regs) : Prop where
  debugResources : DebugResourcesWellFormed r
  pmuCounters : PmuCountersWellFormed r
  paMax : PAMaxWellFormed r
  zeroBlock : ZeroBlockWellFormed r
  brbeRecords : BrbeRecordsWellFormed r
  rmeDependencies : RmeDependencies r
  /-- (v2.4) The encoding atoms. -/
  encoding : EncodingReady r

instance (r : Regs) : Decidable (PmuCountersWellFormed r) :=
    inferInstanceAs (Decidable
      (0 ≤ Register.NUM_PMU_COUNTERS.get r ∧ Register.NUM_PMU_COUNTERS.get r ≤ 31))
instance (r : Regs) : Decidable (PAMaxWellFormed r) :=
    inferInstanceAs (Decidable
      (Register.__supported_pa_size.get r ∈ ([32, 36, 40, 42, 44, 48, 52, 56] : List Int)))

end IsaWitness.Std
