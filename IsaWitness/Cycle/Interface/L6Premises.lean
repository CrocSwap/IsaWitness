/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.L6Boundary
public import IsaWitness.Cycle.Interface.S3.V2
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22

/-!
# L6 Release Premises thin interface (D1040 Phase 0 [F], Lane L1 / M2)

Cycle-start premises grouped by supplier (`ChipPremises`, `OsMaintainedPremises`,
`WordPremises`, `RunPremises`, `L1CycleStartPremises`, `L1CycleStartPremises357S`),
plus `ReadableLeaf`, `flatWordAt`, `SvcHost`, and the Lane L1 `L6PremisesFacts` contract.
-/

@[expose] public noncomputable section

namespace IsaWitness.Std.Release
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Translate
set_option autoImplicit false

/-- The access an EL0 data read makes (aligned, non-fetch). -/
abbrev readAccess : Translate.Access :=
  { fetch := false, read := true, write := false, aligned := true }

/-- The address passes the data range check and any selected leaf permits an EL0 read. -/
def ReadableLeaf (s : State) (va : BitVec 64) : Prop :=
  ∀ c, cfgAt s va = some c →
    c.vaOutOfRange readAccess va = false ∧
    ∀ reads l a d t,
      c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {} = (reads, .ok (l, a, d, t)) →
      (c.el0Perms t d.toNat).r = true

/-- Four little-endian bytes of a total virtual memory. -/
def flatWordAt (f : BitVec 64 → BitVec 8) (v : BitVec 64) : BitVec 32 :=
  BitVec.ofNat 32 ((f v).toNat + 256 * (f (v + 1)).toNat + 65536 * (f (v + 2)).toNat +
    16777216 * (f (v + 3)).toNat)

/-- Host routing condition (`HCR_EL2.E2H = 1 ∧ HCR_EL2.TGE = 1`) for the SVC corollary. -/
def SvcHost (s : State) : Prop :=
  _get_HCR_EL2_Type_E2H (Register.HCR_EL2.get s.regs) = 1#1 ∧
  _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = 1#1

/-- DC GVA / DC GZVA words (`SYS #3, C7, C4, #3 / #4, Xt`): out of L1 land scope. -/
def SysTagZeroWord (w : BitVec 32) : Bool :=
  (w &&& 0xFFFFFFE0#32 == 0xD50B7460#32) || (w &&& 0xFFFFFFE0#32 == 0xD50B7480#32)

/-- Apply a register restriction to bits 19:5 of an A64 MRS/MSR word. -/
def regFields357S (w : BitVec 32) (P : Int → Int → Int → Int → Int → Prop) : Prop :=
  P (2 + (w.extractLsb' 19 1).toNat : Nat) (w.extractLsb' 16 3).toNat
    (w.extractLsb' 12 4).toNat (w.extractLsb' 8 4).toNat (w.extractLsb' 5 3).toNat

/-- Read register exclusions for `WordOK357S`. -/
def read357S (a b n m d : Int) : Prop :=
  SysGen.NotImpDefEnc (BitVec.ofInt 2 a) (BitVec.ofInt 4 n) ∧ NotPmxevCntrEnc a b n m d

/-- Write register exclusions for `WordOK357S`. -/
def write357S (a b n m d : Int) : Prop :=
  SysGen.NotImpDefEnc (BitVec.ofInt 2 a) (BitVec.ofInt 4 n) ∧
  NotPmuTempxtEnc a b n m d ∧ NotDbgTempxtEnc a b n m d ∧ NotGicTempxtEnc a b n m d

/-- Structural word scope for `LandScopeQ357S` (A30 + D322/D332/D335/D357 cuts). -/
def WordOK357S (w : BitVec 32) : Prop :=
  (ImpDefSysWord w = false ∧ LdxpOverlap128Word w = false ∧ SysTagZeroWord w = false) ∧
  (w &&& 0xfff00000#32 = 0xd5300000#32 → regFields357S w read357S) ∧
  (w &&& 0xfff00000#32 = 0xd5100000#32 → regFields357S w write357S)

/-- `WordOK357S` at every successful fetch alternative of `s.regs._PC`. -/
def WordFetch357S (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) : Prop :=
  ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
      s.regs._PC).alts,
    ∀ pa a g p, alt.outcome = .ok pa a g p →
      WordOK357S (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa)

/-- Premises fixed by the chip and EL3 firmware configuration. -/
structure ChipPremises (s : State) : Prop where
  aa64el0 : featureAt s.regs .FEAT_AA64EL0 = true
  noAArch32Above :
    featureAt s.regs .FEAT_AA32EL1 = false ∧
    featureAt s.regs .FEAT_AA32EL2 = false ∧
    featureAt s.regs .FEAT_AA32EL3 = false
  implementationParameters : ImplementationParametersWellFormed s.regs
  securityEncoding : SecurityEncodingValid s.regs
  census : CensusReady s.regs
  intCfg : UserView.CycleInterruptEntryConfig s.regs
  nonSecure : UserView.NonSecureCycle s.regs
  gcsEnRes0 : featureAt s.regs .FEAT_GCS = false →
    _get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get s.regs) = 0#1
  ls64Dep : featureAt s.regs .FEAT_LS64_V = true ∨ featureAt s.regs .FEAT_LS64_ACCDATA = true →
    featureAt s.regs .FEAT_LS64 = true
  noMteStoreOnly : featureAt s.regs .FEAT_MTE_STORE_ONLY = false
  mte4PAuth2 : featureAt s.regs .FEAT_MTE4 = true → featureAt s.regs .FEAT_PAuth2 = true
  el3SysTrapRes0 :
    (featureAt s.regs .FEAT_SME = false →
      _get_CPTR_EL3_Type_ESM (Register.CPTR_EL3.get s.regs) = 0#1) ∧
    (featureAt s.regs .FEAT_S1PIE = false → featureAt s.regs .FEAT_S1POE = false →
      _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get s.regs) = 0#1)

/-- Premises maintained by EL1/EL2 software at every EL0 cycle start. -/
structure OsMaintainedPremises (s : State) : Prop where
  software : KernelMaintainedCfg s.regs
  debugOff : Debug.Off s
  catchQuiet : Exception.CatchQuiet s
  cycleReady : CycleReady s.regs
  syncCfg : UserView.CycleSynchronousEntryConfig s.regs
  memCfg : Mem.Store.MemPremises s
  pmuUserOff : PerfUserAccessOff s
  noStep : s.regs.PSTATE.SS = 0#1
  dataBacked : Cycle.DataMemoryBacked s

/-- Premises about the fetched instruction word and inventory (parameterized by `canon`). -/
structure WordPremises (canon inv : InventoryWitnesses) (s : State) (c : Translate.Cfg)
    (acc : AccessDescriptor) : Prop where
  witnessed :
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
        s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        ∀ f, classifyForm (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = some f →
          (inv f).isSome
  classified :
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
        s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        classifyForm (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) ≠ none
  noLdxpDefect :
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
        s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        LdxpOverlap128Word (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = false
  noImpDefSys :
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
        s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        ImpDefSysWord (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = false
  esbCfg :
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
        s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        EsbWord (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = true →
          s.regs.PSTATE.A = 0#1 ∧ VEsbActive s.regs = false ∧
            _get_EDSCR_Type_INTdis (Register._EDSCR.get s.regs) = 0b00#2
  ls64Out : featureAt s.regs .FEAT_LS64 = true → ∀ f ∈ ls64Forms, inv f = none
  invCanon : ∀ (f : Form) (w : FormWitness f), inv f = some w → canon f = some w

/-- Run-state premises at an EL0 cycle start. -/
structure RunPremises (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) : Prop where
  el0 : s.regs.PSTATE.EL = 0#2
  aarch64 : s.regs.PSTATE.nRW = 0#1
  seeClean : Register.SEE.get s.regs < 0
  noTx : featureAt s.regs .FEAT_TME = false ∨ s.regs.TSTATE.depth = 0
  hacc : ifetchAcc s = some acc
  tr : FetchTranslationOutcome s s.regs._PC c acc
  noResidual : (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
      s.regs._PC).residuals = []
  hnoReset : BttNotReset s.regs
  hnoIllegal : s.regs.PSTATE.IL = 0#1

/-- L1 cycle-start premises grouped by supplier (D186, generic in `canon`). -/
structure L1CycleStartPremises (canon inv : InventoryWitnesses) (s : State) (c : Translate.Cfg)
    (acc : AccessDescriptor) : Prop where
  chip : ChipPremises s
  osMaintained : OsMaintainedPremises s
  word : WordPremises canon inv s c acc
  runState : RunPremises s c acc

/-- Word premises extended with `WordFetch357S`. -/
structure WordPremises357S (canon inv : InventoryWitnesses) (s : State) (c : Translate.Cfg)
    (acc : AccessDescriptor) : Prop extends WordPremises canon inv s c acc where
  word357 : WordFetch357S s c acc

/-- L1 cycle-start premises, structural word version (D368, generic in `canon`). -/
structure L1CycleStartPremises357S (canon inv : InventoryWitnesses) (s : State)
    (c : Translate.Cfg) (acc : AccessDescriptor) : Prop where
  chip : ChipPremises s
  osMaintained : OsMaintainedPremises s
  word : WordPremises357S canon inv s c acc
  runState : RunPremises s c acc

/-- Only an SVC receipt can require a four-byte PC correction. -/
def EntryOffset (s t : State) : Prop :=
  ∃ k : BitVec 64, (k = 0#64 ∨ k = 4#64) ∧
    {projRegs t with pc := (projRegs t).pc - k} = projRegs s ∧
    (k = 4#64 → ((Boundary.entryEsr t).toNat >>> 26) % 64 = 21 ∧ Boundary.cycleSvcWord s ≠ none)

/-- Converse for host SVC receipt: saved PC identifies the following instruction. -/
def EntryHostPC (s t : State) : Prop :=
  SvcHost s → ((Boundary.entryEsr t).toNat >>> 26) % 64 = 21 →
    Boundary.cycleSvcWord s ≠ none → (projRegs t).pc - 4#64 = (projRegs s).pc

/-- [F] Lane L1 (`M2`) Release.Premises contract. -/
class L6PremisesFacts (canon : InventoryWitnesses) : Prop where
  readableLeaf_fetch_read : ∀ {s : State} {va : BitVec 64} (_ : ReadableLeaf s va)
    {b : BitVec 8}, el0FetchByte? s va = some b → el0ReadByte? s va = some b
  wordPremises_of_flat : ∀ {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {inv : InventoryWitnesses} (_ : RunPremises s c acc) (f : BitVec 64 → BitVec 8)
    (_ : s.regs._PC.toNat % 4 = 0)
    (_ : ∀ i : Fin 4, ReadableLeaf s (s.regs._PC + BitVec.ofNat 64 i.val))
    (_ : ∀ i : Fin 4, ∀ b, el0ReadByte? s (s.regs._PC + BitVec.ofNat 64 i.val) = some b →
      f (s.regs._PC + BitVec.ofNat 64 i.val) = b)
    (_ : ∃ k, classifyForm (flatWordAt f s.regs._PC) = some k ∧ (inv k).isSome)
    (_ : LdxpOverlap128Word (flatWordAt f s.regs._PC) = false)
    (_ : ImpDefSysWord (flatWordAt f s.regs._PC) = false)
    (_ : EsbWord (flatWordAt f s.regs._PC) = true →
      s.regs.PSTATE.A = 0#1 ∧ VEsbActive s.regs = false ∧
      _get_EDSCR_Type_INTdis (Register._EDSCR.get s.regs) = 0b00#2)
    (_ : featureAt s.regs .FEAT_LS64 = true → ∀ k ∈ ls64Forms, inv k = none)
    (_ : ∀ k w, inv k = some w → canon k = some w)
    {P : BitVec 32 → Prop} (_ : P (flatWordAt f s.regs._PC)),
    WordPremises canon inv s c acc ∧
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
        s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        P (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa)
  svc_no_retry : ∀ (real : Type) [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor},
    L1CycleStartPremises357S canon inv s c acc → Boundary.cycleSvcWord s ≠ none →
    ¬ NoTargetRetryV2 real inv s t
  entryHostPC_of_cycle : ∀ (real : Type) [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor},
    L1CycleStartPremises357S canon inv s c acc → CfgScope s → WitnessedRetry inv s c acc →
    (__TopLevel (real := real) () : SailM Unit) s = .ok () t → t.regs.PSTATE.EL ≠ 0#2 →
    EntryHostPC s t

end IsaWitness.Std.Release
