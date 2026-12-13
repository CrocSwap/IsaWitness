/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryBranchRuns
public import IsaWitness.ModelIface.Arch.Exception.Internal.BranchPc
public import IsaWitness.ModelIface.Arch.Exception.Feat
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryProfileRuns
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryCatchRuns
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryBranchReads
public import IsaWitness.ModelIface.Arch.Exception.Internal.PostValuesTail
public import IsaWitness.ModelIface.Arch.Exception.Internal.Post5Tail
public import IsaWitness.ModelIface.Core.Tools.ReadCongr

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

/-! The exception vector branch reaches its target, including the in-flight SPE sample path. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.Exception

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false

private theorem vbarCurrent_entry_ok (el : BitVec 2) (s : State) (hAt : s.regs.PSTATE.EL = el)
    (hne : el ≠ EL0) : ∃ addr t, VBAR_read__1 () s = .ok addr t ∧ t.regs = s.regs := by
  have hReg : S1TranslationRegime__1 () s = .ok el s := by
    simp [S1TranslationRegime__1, S1TranslationRegime, hAt, bne_iff_ne.mpr hne, bind, EStateM.bind,
      PreSail.readReg_apply, pure_apply]
  suffices ∃ addr t, VBAR_read el s = .ok addr t ∧ t.regs = s.regs by
    obtain ⟨addr, t, hr, hRegs⟩ := this
    exact ⟨addr, t, by simp [VBAR_read__1, bind, EStateM.bind, hReg, hr], hRegs⟩
  rcases IsaWitness.Std.Kit.Tools.ReadCongr.bv2_cases el with rfl | rfl | rfl | rfl
  · exact False.elim (hne rfl)
  all_goals exact ⟨_, bumpState 706 s, rfl, rfl⟩

private theorem el2Enabled_a64_controls (s : State) (h3 : featureAt s.regs .FEAT_AA32EL3 = false) :
    (el2Enabled s).1 =
      (haveEL s.regs EL2 && (!haveEL s.regs EL3 ||
        (_get_SCRType_NS (scrGen s.regs) == 1#1) ||
        (featureAt s.regs .FEAT_SEL2 && _get_SCR_EL3_Type_EEL2 (Register.SCR_EL3.get s.regs) ==
            1#1))) := by
  have hMode : (elUsing EL3 (bumpState 490 s)).1 = false := by
    have h : haveAArch32EL s.regs EL3 = false := by
      simp (config := {decide := true}) [haveAArch32EL, h3, bump_regs]
    simp [elUsing, elK, h, isSecureBelowEL3_regs, bump_regs]
  by_cases h2 : haveEL s.regs EL2 <;> by_cases h3' : haveEL s.regs EL3 <;>
    by_cases ns : _get_SCRType_NS (scrGen s.regs) = 1#1 <;> by_cases sel2 : featureAt s.regs
        .FEAT_SEL2 <;>
    simp [el2Enabled, isSecureEL2Enabled, h2, h3', ns, sel2, bump_regs, hMode]


theorem el2Enabled_eq_of_a64_controls (s t : State)
    (no32EL3 : featureAt s.regs .FEAT_AA32EL3 = false)
    (a64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (features : t.regs.FeatureImpl = s.regs.FeatureImpl)
    (scr : Register.SCR_EL3.get t.regs = Register.SCR_EL3.get s.regs) :
    (el2Enabled t).1 = (el2Enabled s).1 := by
  have h3 : featureAt t.regs .FEAT_AA32EL3 = false := by simpa [featureAt, features] using no32EL3
  have h64s : haveAArch64 s.regs = true := by simp [haveAArch64, a64]
  have h64t : haveAArch64 t.regs = true := by
      simpa only [haveAArch64, featureAt, features] using h64s
  simp only [el2Enabled_a64_controls _ no32EL3, el2Enabled_a64_controls _ h3, haveEL,
    scrGen, h64s, h64t, ite_true, featureAt, features, scr]


omit hMF in
private def sampleInFlight (target : BitVec 64) : SailM Unit := do
  let branch_type := BranchType.BranchType_EXCEPTION
  let conditional := false
  let taken_flag := true
  let is_direct : Bool :=
    ((BEq.beq branch_type BranchType.BranchType_DIR) || (BEq.beq branch_type
        BranchType.BranchType_DIRCALL))
  writeReg Register.SPESampleClass 0b10#2
  let w__17 ← (( do readReg Register.SPESampleSubclass ) : SailM (BitVec 8) )
  writeReg Register.SPESampleSubclass (BitVec.update w__17 1
    (Bit
      (if (is_direct : Bool)
      then 0#1
      else 1#1)))
  let w__18 ← (( do readReg Register.SPESampleSubclass ) : SailM (BitVec 8) )
  writeReg Register.SPESampleSubclass (BitVec.update w__18 0
    (Bit
      (if (conditional : Bool)
      then 1#1
      else 0#1)))
  writeReg Register.SPESampleOpType OpType.OpType_Branch
  if (taken_flag : Bool)
  then
    (do
      ArmFull.assert (55 <b (Sail.BitVec.length target))
          "sail-inputs/03-v8_base.sail:6767.38-6767.39"
      let w__19 ← (( do readReg Register.SPESampleAddress ) : SailM (Vector (BitVec 64) 32) )
      let w__20 ← (( do readReg Register.SPESampleAddress ) : SailM (Vector (BitVec 64) 32) )
      writeReg Register.SPESampleAddress (vectorUpdate w__19 SPEAddrPosBranchTarget
        (Sail.BitVec.updateSubrange (GetElem?.getElem! w__20 SPEAddrPosBranchTarget) 55 0
          (Sail.BitVec.extractLsb target 55 0)))
      let ns ← (( do (undefined_bitvector_at (← occLabel 597) 1) ) : SailM (BitVec 1) )
      let nse ← (( do (undefined_bitvector_at (← occLabel 598) 1) ) : SailM (BitVec 1) )
      let w__21 ← (( do (CurrentSecurityState ()) ) : SailM SecurityState )
      let (ns, nse) ← (( do
        match w__21 with
        | .SS_Secure =>
          (let ns : (BitVec 1) := 0#1
          let nse : (BitVec 1) := 0#1
          (pure ((ns, nse))))
        | .SS_NonSecure =>
          (let ns : (BitVec 1) := 1#1
          let nse : (BitVec 1) := 0#1
          (pure ((ns, nse))))
        | .SS_Realm =>
          (let ns : (BitVec 1) := 1#1
          let nse : (BitVec 1) := 1#1
          (pure ((ns, nse))))
        | _ =>
          (do
            (Unreachable ())
            (pure ((ns, nse)))) ) : SailM ((BitVec 1) × (BitVec 1)) )
      let w__22 ← (( do readReg Register.SPESampleAddress ) : SailM (Vector (BitVec 64) 32) )
      let w__23 ← (( do readReg Register.SPESampleAddress ) : SailM (Vector (BitVec 64) 32) )
      writeReg Register.SPESampleAddress (vectorUpdate w__22 SPEAddrPosBranchTarget
        (BitVec.update (GetElem?.getElem! w__23 SPEAddrPosBranchTarget) 63 (Bit ns)))
      let w__24 ← (( do readReg Register.SPESampleAddress ) : SailM (Vector (BitVec 64) 32) )
      let w__25 ← (( do readReg Register.SPESampleAddress ) : SailM (Vector (BitVec 64) 32) )
      writeReg Register.SPESampleAddress (vectorUpdate w__24 SPEAddrPosBranchTarget
        (BitVec.update (GetElem?.getElem! w__25 SPEAddrPosBranchTarget) 60 (Bit nse)))
      let w__26 ← (( do readReg Register.SPESampleAddress ) : SailM (Vector (BitVec 64) 32) )
      let w__27 ← (( do readReg Register.SPESampleAddress ) : SailM (Vector (BitVec 64) 32) )
      let w__28 ← (( do readReg Register.PSTATE ) : SailM ProcState )
      writeReg Register.SPESampleAddress (vectorUpdate w__26 SPEAddrPosBranchTarget
        (Sail.BitVec.updateSubrange (GetElem?.getElem! w__27 SPEAddrPosBranchTarget) 62 61
          w__28.EL))
      let w__29 ← (( do readReg Register.SPESampleAddressValid ) : SailM (Vector Bool 32) )
      writeReg Register.SPESampleAddressValid (vectorUpdate w__29 SPEAddrPosBranchTarget true))
  else (pure (()))
  let w__30 ← (( do readReg Register.SPESampleEvents ) : SailM (BitVec 64) )
  writeReg Register.SPESampleEvents (BitVec.update w__30 6
    (Bit
      (if ((! taken_flag) : Bool)
      then 1#1
      else 0#1)))

omit hMF in
private def branchRecordSample (target : BitVec 64) : SailM Unit := do
  let taken_flag := true
  let w__15 ← (( do (StatisticalProfilingEnabled ()) ) : SailM Bool )
  if ((! w__15) : Bool)
  then
    (do
      if (taken_flag : Bool)
      then
        (do
          writeReg Register.SPESamplePreviousBranchAddressValid false)
      else (pure (())))
  else
    (do
      let w__16 ← (( do readReg Register.SPESampleInFlight ) : SailM Bool )
      if (w__16 : Bool)
      then
        (sampleInFlight target)
      else (pure (())))

private theorem speBranch_split (target : BitVec 64) :
    SPEBranch target .BranchType_EXCEPTION false true = (do
      let _isDirect ← undefined_bool_at (← occLabel 593) ()
      let _prev ← undefined_bool_at (← occLabel 594) ()
      let w ← readReg Register.PMSIDR_EL1
      if !(IsZero (_get_PMSIDR_EL1_Type_PBT w)) then
        let _ ← StatisticalProfilingEnabled ()
        branchRecordSample target
      else branchRecordSample target) := by
  have impERET : __IMPDEF_boolean "SPE prev br on eret" = (pure false : SailM Bool) := rfl
  have impExc : __IMPDEF_boolean "SPE prev br on exception" = (pure false : SailM Bool) := rfl
  have impISB : __IMPDEF_boolean "SPE prev br on isb" = (pure false : SailM Bool) := rfl
  simp only [SPEBranch, SPEBranch__1, branchRecordSample, sampleInFlight, impERET, impExc, impISB,
      bind_assoc, pure_bind,
    Bool.and_false, Bool.false_eq_true, ite_false, ite_true, ite_bind_eq]
  try rfl



omit hMF in
private def controlKey (s : State) :=
  (s.regs.PSTATE.EL, s.regs.PSTATE.nRW, s.regs.FeatureImpl, Register.SCR_EL3.get s.regs)

omit hMF in
private def finishes {α : Type} (x : SailM α) (s : State) : Prop :=
  ∃ v t, x s = .ok v t ∧ controlKey t = controlKey s

private theorem finishes_bind {α β : Type} {s : State} {x : SailM α} {k : α → SailM β}
    (hx : finishes x s) (hk : ∀ v t, controlKey t = controlKey s → finishes (k v) t) :
    finishes (x >>= k) s := by
  obtain ⟨v, t, h, hKey⟩ := hx
  obtain ⟨res, u, hu, hKeyU⟩ := hk v t hKey
  exact ⟨res, u, (bind_okS h).trans hu, hKeyU.trans hKey⟩

private theorem controlKey_transports (s t : State) (hKey : controlKey t = controlKey s)
    (noRme : featureAt s.regs .FEAT_RME = false) (no32 : noAArch32Above s.regs)
    (a64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (enabled : s.regs.PSTATE.EL = EL2 → (el2Enabled s).1 = true) :
    featureAt t.regs .FEAT_RME = false ∧ noAArch32Above t.regs ∧
    featureAt t.regs .FEAT_AA64EL0 = true ∧
    (t.regs.PSTATE.EL = EL2 → (el2Enabled t).1 = true) := by
  obtain ⟨el, _, ft, scr⟩ := by simpa only [controlKey, Prod.mk.injEq] using hKey
  refine ⟨?_, ?_, ?_, fun h =>
      (el2Enabled_eq_of_a64_controls s t no32.2.2 a64 ft scr).trans (enabled (el ▸ h))⟩
  · simpa only [featureAt, ft] using noRme
  · simpa only [noAArch32Above, featureAt, ft] using no32
  · simpa only [featureAt, ft] using a64

private theorem finishes_current_bind {α : Type} (s : State) (k : SecurityState → SailM α)
    (noRme : featureAt s.regs .FEAT_RME = false) (no32 : noAArch32Above s.regs)
    (enabled : s.regs.PSTATE.EL = EL2 → (el2Enabled s).1 = true)
    (hk : ∀ sec t, (sec = .SS_Secure ∨ sec = .SS_NonSecure) →
      t.regs = s.regs → finishes (k sec) t) :
    finishes (CurrentSecurityState () >>= k) s := by
  obtain ⟨sec, t, hr, hSec⟩ := securityAtEL_noRme_class s.regs.PSTATE.EL s noRme no32 enabled
  have h : CurrentSecurityState () s = .ok sec t := by
    have read : readReg Register.PSTATE s = .ok s.regs.PSTATE s := rfl
    simpa only [CurrentSecurityState, bind, EStateM.bind, read] using hr
  have hR := Iesb.currentSecurity_regs s
  rw [h] at hR
  change t.regs = s.regs at hR
  obtain ⟨res, v, hv, hvKey⟩ := hk sec t hSec hR
  exact ⟨res, v, (bind_okS h).trans hv, hvKey.trans (by simp only [controlKey, hR])⟩

local macro "sampleStep" : tactic => `(tactic|
  first
  | with_reducible refine finishes_bind ?_ (fun _ _ _ => ?_)
  | solve | exact ⟨_, _, rfl, rfl⟩)

set_option maxHeartbeats 350000 in
private theorem sampleInFlight_ok (target : BitVec 64) (s : State)
    (noRme : featureAt s.regs .FEAT_RME = false) (no32 : noAArch32Above s.regs)
    (a64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (enabled : s.regs.PSTATE.EL = EL2 → (el2Enabled s).1 = true) :
    finishes (sampleInFlight target) s := by
  have hInst :
      ((.BranchType_EXCEPTION : BranchType) == .BranchType_DIR ||
      ((.BranchType_EXCEPTION : BranchType) == .BranchType_DIRCALL)) = false := rfl
  have len : (55 <b Sail.BitVec.length target) = true := rfl
  have hAssert : ArmFull.assert true "sail-inputs/03-v8_base.sail:6767.38-6767.39" =
      (pure () : SailM Unit) := rfl
  simp only [sampleInFlight, hInst, Bool.false_eq_true, ite_false, ite_true, Bool.not_true, len,
      hAssert,
    bind_assoc, pure_bind]
  -- Use the current-security success theorem only at the actual query.
  have allKey : ∀ t, controlKey t = controlKey s → featureAt t.regs .FEAT_RME = false ∧
      noAArch32Above t.regs ∧ (t.regs.PSTATE.EL = EL2 → (el2Enabled t).1 = true) := by
    intro t ht
    obtain ⟨hR, h32, _, hE⟩ := controlKey_transports s t ht noRme no32 a64 enabled
    exact ⟨hR, h32, hE⟩
  refine finishes_bind ⟨_, _, rfl, rfl⟩ fun _ u1 h1 => ?_
  refine finishes_bind ⟨_, _, rfl, rfl⟩ fun _ u2 h2 => ?_
  refine finishes_bind ⟨_, _, rfl, rfl⟩ fun _ u3 h3 => ?_
  refine finishes_bind ⟨_, _, rfl, rfl⟩ fun _ u4 h4 => ?_
  refine finishes_bind ⟨_, _, rfl, rfl⟩ fun _ u5 h5 => ?_
  refine finishes_bind ⟨_, _, rfl, rfl⟩ fun _ u6 h6 => ?_
  refine finishes_bind ⟨_, _, rfl, rfl⟩ fun _ u7 h7 => ?_
  refine finishes_bind ⟨_, _, rfl, rfl⟩ fun _ u8 h8 => ?_
  refine finishes_bind ⟨_, _, rfl, rfl⟩ fun _ u9 h9 => ?_
  refine finishes_bind ⟨_, _, rfl, rfl⟩ fun _ u10 h10 => ?_
  refine finishes_bind ⟨_, _, rfl, rfl⟩ fun _ u11 h11 => ?_
  refine finishes_bind ⟨_, _, rfl, rfl⟩ fun _ u12 h12 => ?_
  refine finishes_bind ⟨_, _, rfl, rfl⟩ fun _ u13 h13 => ?_
  have ek : controlKey u13 = controlKey s := (h13.trans (h12.trans (h11.trans (h10.trans (h9.trans
      (h8.trans (h7.trans (h6.trans (h5.trans (h4.trans (h3.trans (h2.trans h1))))))))))))
  obtain ⟨hR,h32,hE⟩ := allKey u13 ek
  refine finishes_current_bind _ _ hR h32 hE (fun sec u hc _ => ?_)
  rcases hc with rfl | rfl <;> simp only [pure_bind]
  all_goals repeat sampleStep


private theorem statisticalCurrent_finishes (s : State) (hne : s.regs.PSTATE.EL ≠ EL0)
    (noRme : featureAt s.regs .FEAT_RME = false) (no32 : noAArch32Above s.regs)
    (a64 : featureAt s.regs .FEAT_AA64EL0 = true) (rw0 : s.regs.PSTATE.nRW = 0#1)
    (enabled : s.regs.PSTATE.EL = EL2 → (el2Enabled s).1 = true) :
    finishes (StatisticalProfilingEnabled ()) s := by
  obtain ⟨b, t, h, hr⟩ :=
    statisticalProfile_entry_ok s.regs.PSTATE.EL s hne noRme no32 a64 rw0 enabled
  have read : readReg Register.PSTATE s = .ok s.regs.PSTATE s := rfl
  exact ⟨b, t, by simpa only [StatisticalProfilingEnabled, bind, EStateM.bind, read] using h,
    by simp only [controlKey, hr]⟩

private theorem branchRecordSample_ok (target : BitVec 64) (s : State) (hne : s.regs.PSTATE.EL ≠
    EL0)
    (noRme : featureAt s.regs .FEAT_RME = false) (no32 : noAArch32Above s.regs)
    (a64 : featureAt s.regs .FEAT_AA64EL0 = true) (rw0 : s.regs.PSTATE.nRW = 0#1)
    (enabled : s.regs.PSTATE.EL = EL2 → (el2Enabled s).1 = true) :
    finishes (branchRecordSample target) s := by
  unfold branchRecordSample
  refine finishes_bind (statisticalCurrent_finishes s hne noRme no32 a64 rw0 enabled) ?_
  intro active t ht
  cases active
  · exact ⟨(), _, rfl, rfl⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    refine finishes_bind
        (show finishes (readReg Register.SPESampleInFlight) t from ⟨_, t, rfl, rfl⟩) ?_
    intro flight u hu
    cases flight
    · exact ⟨(), u, rfl, rfl⟩
    · obtain ⟨hR, h32, h64, hEn⟩ := controlKey_transports s u (hu.trans ht) noRme no32 a64 enabled
      exact sampleInFlight_ok target u hR h32 h64 hEn

private theorem speException_finishes (target : BitVec 64) (s : State) (hne : s.regs.PSTATE.EL ≠
    EL0)
    (noRme : featureAt s.regs .FEAT_RME = false) (no32 : noAArch32Above s.regs)
    (a64 : featureAt s.regs .FEAT_AA64EL0 = true) (rw0 : s.regs.PSTATE.nRW = 0#1)
    (enabled : s.regs.PSTATE.EL = EL2 → (el2Enabled s).1 = true) :
    finishes (SPEBranch target .BranchType_EXCEPTION false true) s := by
  have stats (t : State) (ht : controlKey t = controlKey s) : finishes (StatisticalProfilingEnabled
      ()) t := by
    obtain ⟨hR, h32, h64, hEn⟩ := controlKey_transports s t ht noRme no32 a64 enabled
    have hel : t.regs.PSTATE.EL = s.regs.PSTATE.EL := congrArg Prod.fst ht
    have hn : t.regs.PSTATE.nRW = s.regs.PSTATE.nRW := congrArg (fun k => k.2.1) ht
    exact statisticalCurrent_finishes t (hel ▸ hne) hR h32 h64 (hn ▸ rw0) hEn
  have recordSample (t : State) (ht : controlKey t = controlKey s) : finishes (branchRecordSample
      target) t := by
    obtain ⟨hR, h32, h64, hEn⟩ := controlKey_transports s t ht noRme no32 a64 enabled
    have hel : t.regs.PSTATE.EL = s.regs.PSTATE.EL := congrArg Prod.fst ht
    have hn : t.regs.PSTATE.nRW = s.regs.PSTATE.nRW := congrArg (fun k => k.2.1) ht
    exact branchRecordSample_ok target t (hel ▸ hne) hR h32 h64 (hn ▸ rw0) hEn
  rw [speBranch_split]
  refine finishes_bind ⟨_, _, rfl, rfl⟩ fun _ t ht => ?_
  refine finishes_bind ⟨_, _, rfl, rfl⟩ fun _ u hu => ?_
  refine finishes_bind ⟨_, _, rfl, rfl⟩ fun _ v hv => ?_
  refine finishes_bind ⟨_, _, rfl, rfl⟩ fun _ w hw => ?_
  refine finishes_bind ⟨_, _, rfl, rfl⟩ fun reg x hx => ?_
  have all : controlKey x = controlKey s := hx.trans (hw.trans (hv.trans (hu.trans ht)))
  split
  · exact finishes_bind (stats x all) fun _ y hy => recordSample y (hy.trans all)
  · exact recordSample x all


private theorem branchException_finishes (target : BitVec 64) (s : State)
    (hne : s.regs.PSTATE.EL ≠ EL0) (haveLevel : haveEL s.regs s.regs.PSTATE.EL = true)
    (noRme : featureAt s.regs .FEAT_RME = false) (no32 : noAArch32Above s.regs)
    (a64 : featureAt s.regs .FEAT_AA64EL0 = true) (rw0 : s.regs.PSTATE.nRW = 0#1)
    (enabled : s.regs.PSTATE.EL = EL2 → (el2Enabled s).1 = true) :
    finishes (BranchTo target .BranchType_EXCEPTION false) s := by
  have l32 : (BitVec.length target == 32) = false := rfl
  have l64 : (BitVec.length target == 64) = true := rfl
  have hb : (BranchType.BranchType_EXCEPTION == BranchType.BranchType_DIR ||
      (BranchType.BranchType_EXCEPTION == BranchType.BranchType_INDIR ||
        (BranchType.BranchType_EXCEPTION == BranchType.BranchType_DIRCALL ||
          (BranchType.BranchType_EXCEPTION == BranchType.BranchType_INDCALL ||
            BranchType.BranchType_EXCEPTION == BranchType.BranchType_RET)))) = false := by decide
  let u := { s with regs := Register.Branchtypetaken.set .BranchType_EXCEPTION s.regs }
  have hHint : Hint_Branch .BranchType_EXCEPTION s = .ok () u := rfl
  have uKey : controlKey u = controlKey s := rfl
  have hMode : UsingAArch32 () u = .ok false u :=
    usingAArch32_false u rw0 (by
      have hu : featureAt u.regs .FEAT_AA64EL0 = true := a64
      simp [hu])
  have hAssert : ArmFull.assert true "sail-inputs/03-v8_base.sail:6807.50-6807.51" =
      (pure () : SailM Unit) := rfl
  have hRead : readReg Register.PSTATE u = .ok u.regs.PSTATE u := rfl
  obtain ⟨addr, v, hv, hr⟩ := branchAddr_entry_ok target u.regs.PSTATE.EL u rfl hne haveLevel no32
      rw0 a64
  have vKey : controlKey v = controlKey s := by simp only [controlKey, hr]; exact uKey
  have hLev : v.regs.PSTATE.EL = s.regs.PSTATE.EL := congrArg Prod.fst vKey
  have hRW : v.regs.PSTATE.nRW = 0#1 := (congrArg (fun a => a.2.1) vKey).trans rw0
  obtain ⟨hR, h32, h64, hEn⟩ := controlKey_transports s v vKey noRme no32 a64 enabled
  have hSpe (w : State) : HaveStatisticalProfiling () w = .ok (featureAt w.regs .FEAT_SPE) w :=
    feature_run _ w
  have brb (w : State) : HaveBRBExt () w = .ok (featureAt w.regs .FEAT_BRBE) w := feature_run _ w
  have prev : ∃ t, (if featureAt v.regs .FEAT_SPE then
      SPEBranch target .BranchType_EXCEPTION false true else pure ()) v = .ok () t ∧
      controlKey t = controlKey v := by
    split
    · obtain ⟨result, t, ht, hh⟩ := speException_finishes target v (hLev ▸ hne) hR h32 h64 hRW hEn
      cases result
      exact ⟨t, ht, hh⟩
    · exact ⟨v, rfl, rfl⟩
  obtain ⟨t, ht, htk⟩ := prev
  let w := { t with regs := Register._PC.set addr t.regs }
  let out := { w with regs := Register.__BranchTaken.set true w.regs }
  have hpc : writeReg Register._PC addr t = .ok ⟨⟩ w := rfl
  have htaken : writeReg Register.__BranchTaken true w = .ok ⟨⟩ out := rfl
  refine ⟨(), out, ?_, htk.trans vKey⟩
  simp only [BranchTo, Sail.BitVec.length, l32, l64, hb, Bool.and_false, Bool.false_eq_true,
    ite_false, ite_true, bind_assoc, pure_bind, bind, EStateM.bind, hHint, hMode, Bool.not_false,
        hAssert,
    pure_apply, hRead, extract64, hv, brb, hSpe]
  cases h : featureAt v.regs .FEAT_SPE <;>
    simp only [h, Bool.false_eq_true, ite_false, ite_true] at ht ⊢
  · obtain rfl : v = t := by simpa only [pure_apply, EStateM.Result.ok.injEq, true_and] using ht
    simp only [hpc, htaken]
  · simp only [EStateM.bind, ht, hpc, htaken]

private theorem vecTail_finishes (vo : Int) (s : State)
    (hne : s.regs.PSTATE.EL ≠ EL0) (haveLevel : haveEL s.regs s.regs.PSTATE.EL = true)
    (noRme : featureAt s.regs .FEAT_RME = false) (no32 : noAArch32Above s.regs)
    (a64 : featureAt s.regs .FEAT_AA64EL0 = true) (rw0 : s.regs.PSTATE.nRW = 0#1)
    (enabled : s.regs.PSTATE.EL = EL2 → (el2Enabled s).1 = true) :
    finishes (vecTail vo) s := by
  obtain ⟨vbar, u, hVbar, hr⟩ := vbarCurrent_entry_ok s.regs.PSTATE.EL s rfl hne
  unfold vecTail
  refine finishes_bind ⟨vbar, u, hVbar, by simp only [controlKey, hr]⟩ ?_
  intro a t ht
  unfold finishes
  obtain ⟨hR, h32, h64, hEn⟩ := controlKey_transports s t ht noRme no32 a64 enabled
  obtain ⟨el, nrw, ft, scr⟩ := by simpa only [controlKey, Prod.mk.injEq] using ht
  have hh : haveEL t.regs t.regs.PSTATE.EL = true := by
      simpa only [el, haveEL, featureAt, ft] using haveLevel
  exact branchException_finishes _ t (el ▸ hne) hh hR h32 h64 (nrw.trans rw0) hEn


theorem vecTail_entry_ok (vo : Int) (s : State)
    (hne : s.regs.PSTATE.EL ≠ EL0) (haveLevel : haveEL s.regs s.regs.PSTATE.EL = true)
    (noRme : featureAt s.regs .FEAT_RME = false) (no32 : noAArch32Above s.regs)
    (a64 : featureAt s.regs .FEAT_AA64EL0 = true) (rw0 : s.regs.PSTATE.nRW = 0#1)
    (enabled : s.regs.PSTATE.EL = EL2 → (el2Enabled s).1 = true) :
    ∃ t, vecTail vo s = .ok () t ∧ t.regs.PSTATE.EL = s.regs.PSTATE.EL ∧
      t.regs.PSTATE.nRW = s.regs.PSTATE.nRW ∧ t.regs.FeatureImpl = s.regs.FeatureImpl ∧
      Register.SCR_EL3.get t.regs = Register.SCR_EL3.get s.regs := by
  obtain ⟨result, t, hr, hk⟩ :=
    vecTail_finishes vo s hne haveLevel noRme no32 a64 rw0 enabled
  cases result
  exact ⟨t, hr, by simpa only [controlKey, Prod.mk.injEq] using hk⟩

end IsaWitness.Std.Exception

