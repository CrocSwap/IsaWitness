/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.CacheMemZeroNoME
public import IsaWitness.Chip.GB10.CacheTaggedMaintenancePhase
import all IsaWitness.Chip.GB10.CacheTaggedMaintenancePhase
import all IsaWitness.Chip.GB10.CacheMemZeroNoME
import all IsaWitness.Chip.GB10.CacheZeroMaintenancePhase
import all IsaWitness.Std.Arch.Fetch.FetchTransport
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.UserView
open IsaWitness.Std.UserView.Decode IsaWitness.Std.UserView.Decode.CacheWalk
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.Exception

namespace IsaWitness.Chip.GB10.CacheMaintenance
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2300000
set_option Elab.async false

/-- The release configuration and the ordinary descriptor bytes needed by a
walk at the selected virtual address. -/
def CacheAddressBacking (s : State) (va : BitVec 64) : Prop :=
  ∃ c, cfgAt s va = some c ∧ c.regime = .Regime_EL20 ∧ c.ha = true ∧
    (c.epd = false → ∀ a ∈ (c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {}).1, DescPresent s a)

theorem CacheAddressBacking.keep {s t : State} {va : BitVec 64} (backing : CacheAddressBacking s va)
    (regs : t.regs = s.regs) (mem : t.mem = s.mem) : CacheAddressBacking t va := by
  obtain ⟨c, cfg, host, ha, bytes⟩ := backing
  refine ⟨c, cfgAt_some_of_regs cfg regs, host, ha, ?_⟩
  intro epd a needed
  have sameMem : memOf t = memOf s := by unfold memOf; rw [mem]
  rw [sameMem] at needed
  simpa only [DescPresent, mem] using bytes epd a needed

private theorem dcZeroBlock64 (s : State) (shape : VheWitnessShape s) :
    Sail.Int.toNatChecked (4 *i (2 ^i (BitVec.toNat (_get_DCZID_EL0_Type_BS (Register.DCZID_EL0.get s.regs))))) = 64 := by
  obtain ⟨i, _, _, census⟩ := shape.hardware
  have known : (gb10.core i).zeroBlockLogWords = some 4#4 := by
    show (core i).zeroBlockLogWords = _
    unfold CoreProfile.zeroBlockLogWords core
    split <;> rfl
  rw [census.zeroBlock 4#4 known]
  rfl

/-- DC GZVA may walk again after its tag operation. The following walk needs
its descriptor backing at the actual post-tag state, including any earlier
access-flag update. -/
def ZeroOperationBacking (start : State) (value : BitVec 64) (dataTag : Bool) : Prop :=
  let va := Align_bits value 64
  CacheAddressBacking start va ∧ (dataTag = true →
    ∀ acc t u, t.regs = start.regs → t.mem = start.mem →
      AArch64_TagMemZero value va acc 64 t = .ok () u → CacheAddressBacking u va)

/-- The real MemZero entry uses the measured 64-byte block, models the tag and
data operations in source order and excludes model errors at both walks. -/
theorem memZero_noME (s : State) (value : BitVec 64) (cachetype : CacheType)
    (which : cachetype = .CacheType_Data ∨ cachetype = .CacheType_Tag ∨ cachetype = .CacheType_Data_Tag)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (shape : VheWitnessShape s)
    (faults : ReturnedCacheFaults s) (tags : TagZeroTranslation s)
    (backing : ZeroOperationBacking s value (cachetype == .CacheType_Data_Tag)) :
    NoME (AArch64_MemZero value cachetype) s := by
  let va := Align_bits value 64
  let tagAccess := (cachetype == .CacheType_Tag) || (cachetype == .CacheType_Data_Tag)
  let tagChecked := cachetype == .CacheType_Data
  have size := dcZeroBlock64 s shape
  have mte : HaveMTE2Ext () s = .ok false s := by
    rw [HaveMTE2Ext, feature_run, gb10_no_mte2 shape.hardware.full]
  obtain ⟨acc, t, created, frame, kind, el, ns, ls64, access, checked, tx, nf, ff⟩ :=
    zeroDescriptor_full_run tagAccess tagChecked s phase shape
  have kindChoice : acc.acctype = .AccessType_DC ∨ acc.acctype = .AccessType_IC ∨
      acc.acctype = .AccessType_DCZero := .inr (.inr kind)
  have plain := And.intro tx (And.intro nf (And.intro ff ls64))
  have pre : CacheAddressBacking t va := backing.1.keep frame.1 frame.2.1
  have atT : walkSnapshot t = walkSnapshot s := congrArg (Footprint.restore walkWrites default) frame.1
  have runTranslation (u : State) (aligned : Bool) (here : CacheAddressBacking u va)
      (current : CycleExecReady u) : NoME (AArch64_TranslateAddress va acc aligned 64) u := by
    obtain ⟨c, cfg, host, ha, bytes⟩ := here
    exact backedCacheTranslateAddress_of_cfg current cfg host ha acc el ns kindChoice plain aligned 64 bytes
  have data (u : State) (same : walkSnapshot u = walkSnapshot s) (here : CacheAddressBacking u va) :
      NoME (AArch64_DataMemZero value va acc 64) u := by
    apply dataMemZero_noME_of_translation value va acc 64 u (cacheWalk_matches gb10 same shape.hardware.full)
    intro q regs mem
    have qSame := (congrArg (Footprint.restore walkWrites default) regs).trans same
    refine ⟨runTranslation q true (here.keep regs mem) (execReady_of_snapshot phase qSame), ?_⟩
    intro ad finish actual
    obtain ⟨frame, safe⟩ := (translateCache s phase faults va acc true 64 kindChoice el ns ls64 q qSame).2
      ad finish actual
    have all := frame.trans qSame
    exact ⟨execReady_of_snapshot phase all, cacheWalk_latch all latch,
      cacheWalk_matches gb10 all shape.hardware.full, safe⟩
  have tagged (tag : acc.tagaccess = true) (untested : acc.tagchecked = false) :
      NoME (AArch64_TagMemZero value va acc 64) t := by
    refine tagMemZero_noME_of_translation value va acc 64 t
      (Decode.cycleExecReady_sameRegs frame.1 phase) (frame.1.symm ▸ latch)
      (frame.1.symm ▸ shape.hardware.full) kind ls64 tag untested ?_
    intro q regs mem
    have qSame := (congrArg (Footprint.restore walkWrites default) regs).trans atT
    refine ⟨runTranslation q (IsAligned__1 va TAG_GRANULE) (pre.keep regs mem) (execReady_of_snapshot phase qSame), ?_⟩
    intro ad finish actual
    obtain ⟨frame, good⟩ := (tags va 64 acc kind el ns ls64 tag untested q qSame).2 ad finish actual
    have all := frame.trans qSame
    exact ⟨execReady_of_snapshot phase all, cacheWalk_latch all latch,
      cacheWalk_matches gb10 all shape.hardware.full, good⟩
  unfold AArch64_MemZero
  refine noME_bindOfRun (show (readReg Register.DCZID_EL0 : SailM (BitVec 64)) s =
    .ok (Register.DCZID_EL0.get s.regs) s from rfl) ?_
  rw [size]
  simp only [show (64 ≤b MAX_ZERO_BLOCK_SIZE) = true by decide, ArmFull.assert, PreSail.assert, ↓reduceIte, pure_bind]
  refine noME_bindOfRun mte ?_
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  refine noME_bindOfRun created ?_
  rcases which with rfl | rfl | rfl
  · simp only [show (CacheType.CacheType_Data == .CacheType_Tag) = false from rfl,
      show (CacheType.CacheType_Data == .CacheType_Data_Tag) = false from rfl,
      show (CacheType.CacheType_Data == .CacheType_Data) = true from rfl,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bool.true_or, pure_bind]
    exact data t atT pre
  · simp only [show (CacheType.CacheType_Tag == .CacheType_Data) = false from rfl,
      show (CacheType.CacheType_Tag == .CacheType_Data_Tag) = false from rfl,
      show (CacheType.CacheType_Tag == .CacheType_Tag) = true from rfl,
      Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    exact noME_bind (tagged access checked) (fun _ u _ => noME_of_ok rfl)
  · simp only [show (CacheType.CacheType_Data_Tag == .CacheType_Tag) = false from rfl,
      show (CacheType.CacheType_Data_Tag == .CacheType_Data) = false from rfl,
      show (CacheType.CacheType_Data_Tag == .CacheType_Data_Tag) = true from rfl,
      Bool.true_or, Bool.false_or, ↓reduceIte]
    refine noME_bind (tagged access checked) fun _ u finished => ?_
    have spec := tagZeroOutcome s value va acc 64 phase latch shape.hardware.full kind ls64 access checked
      (tags va 64 acc kind el ns ls64 access checked)
    have same := ((spec t atT).2 () u finished).trans atT
    exact data u same (backing.2 rfl acc t u frame.1 frame.2.1 finished)

end IsaWitness.Chip.GB10.CacheMaintenance
end
