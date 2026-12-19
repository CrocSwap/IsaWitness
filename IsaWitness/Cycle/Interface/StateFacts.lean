/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Boundary
public import IsaWitness.Cycle.Interface.S3.V2
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22

/-! EL0 read, fetch, word and exception-entry predicates. -/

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

/-- Only an SVC receipt can require a four-byte PC correction. -/
def EntryOffset (s t : State) : Prop :=
  ∃ k : BitVec 64, (k = 0#64 ∨ k = 4#64) ∧
    {projRegs t with pc := (projRegs t).pc - k} = projRegs s ∧
    (k = 4#64 → ((Boundary.entryEsr t).toNat >>> 26) % 64 = 21 ∧ Boundary.cycleSvcWord s ≠ none)

/-- Converse for host SVC receipt: saved PC identifies the following instruction. -/
def EntryHostPC (s t : State) : Prop :=
  SvcHost s → ((Boundary.entryEsr t).toNat >>> 26) % 64 = 21 →
    Boundary.cycleSvcWord s ≠ none → (projRegs t).pc - 4#64 = (projRegs s).pc

end IsaWitness.Std.Release
