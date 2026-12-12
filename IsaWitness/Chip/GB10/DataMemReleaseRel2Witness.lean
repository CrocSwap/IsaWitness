/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.VheWitness
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMemAllFaultRel2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMemAllFaultRel2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischargeRel2
import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.WalkReads
import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import IsaWitness.Std.Arch.Exception.Internal.TranslateFault
import IsaWitness.Std.Arch.Fetch.FetchWord
import IsaWitness.Std.Arch.Fetch.FetchTransport
import all IsaWitness.Std.Arch.Translate.Defs.L2.S1Top
import all IsaWitness.Std.Kit.Translate.Internal.Spec

/-!
# GB10 witness of `Rel2.DataMemRelease`

The GB10 VHE host witness `vheWitness (-1)` with `TCR_EL2.EPD0 = 1` (its `E0PD1` already set): every EL0 stage-1
walk in either VA half is disabled, so every EL0 release translation faults with no descriptor read. Its release
controls hold (the register facts by kernel evaluation), and `Rel2.DataMemRelease` follows from
`Rel2.dataMemRelease_of_allFault`.

Scope: on this state every `MemSingle` call errors, so the release consumers' ok-run conclusions are vacuous here.
The witness shows the predicate is inhabited by a GB10 chip state; it is not a mapped-memory run. `TCR_EL2.EPD0 = 1`
is outside the measured Linux deployment TCR (`vheTcrMask` fixes bit 7 to 0).
-/

namespace IsaWitness.Chip.GB10.DataMemReleaseRel2Witness
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.UserView
open IsaWitness.Chip.GB10
set_option autoImplicit false

public section

/-- The VHE host witness registers with `TCR_EL2.EPD0` (bit 7) set. -/
noncomputable def epdRegs : Regs :=
  let r := (vheWitness (-1)).regs
  Register.TCR_EL2.set (Register.TCR_EL2.get r ||| 0x80#64) r

/-- The witness state. -/
noncomputable def st : State := { vheWitness (-1) with regs := epdRegs }

end

private noncomputable def stB (b : Bool) : State := { st with regs := Register.__ExclusiveMonitorSet.set b st.regs }

private def isSomeNS : Option SecurityState → Bool
  | some .SS_NonSecure => true
  | _ => false

private def isNS : SecurityState → Bool
  | .SS_NonSecure => true
  | _ => false

private def isSomeEL20 : Option Regime → Bool
  | some .Regime_EL20 => true
  | _ => false

private theorem of_isSomeNS {o : Option SecurityState} (h : isSomeNS o = true) : o = some .SS_NonSecure := by
  match o, h with
  | some .SS_NonSecure, _ => rfl

private theorem of_isNS {x : SecurityState} (h : isNS x = true) : x = .SS_NonSecure := by
  match x, h with
  | .SS_NonSecure, _ => rfl

private theorem of_isSomeEL20 {o : Option Regime} (h : isSomeEL20 o = true) : o = some .Regime_EL20 := by
  match o, h with
  | some .Regime_EL20, _ => rfl

/-- Both VA halves select a walk-disabled configuration in which stage 1 is enabled for GPR and SIMD accesses. -/
private noncomputable def halfOk (X : State) (va : BitVec 64) : Bool :=
  (cfgAt X va).any fun c => (c.epd || c.e0pd) &&
    decide (runVal (AArch64_S1Enabled c.regime .AccessType_GPR) X = some true) &&
    decide (runVal (AArch64_S1Enabled c.regime .AccessType_ASIMD) X = some true)

/-- The register facts `InScope` needs at a state. -/
private abbrev ScopeFacts (X : State) : Prop :=
  halfOk X 0#64 = true ∧ halfOk X 0xFFFF000000000000#64 = true ∧
  X.regs.PSTATE.EL = 0#2 ∧ X.regs.PSTATE.nRW = 0#1 ∧
  featureAt X.regs .FEAT_AA64EL0 = true ∧
  (featureAt X.regs .FEAT_AA32EL1 = false ∧ featureAt X.regs .FEAT_AA32EL2 = false ∧
    featureAt X.regs .FEAT_AA32EL3 = false) ∧
  isSomeNS (runVal (CurrentSecurityState ()) X) = true ∧
  Register.SPESampleInFlight.get X.regs = false ∧
  (runVal (AArch64_GenerateDebugExceptions ()) X = some true ∨
    runVal (AArch64_GenerateDebugExceptions ()) X = some false) ∧
  runVal (HaltOnBreakpointOrWatchpoint ()) X = some false ∧
  _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get X.regs) = 0#1

/-- The register facts of the release controls. -/
private abbrev CtrlFacts (X : State) : Prop :=
  Register.__tlb_enabled.get X.regs = false ∧
  featureAt X.regs .FEAT_RME = false ∧
  isSomeEL20 (runVal (TranslationRegime EL0) X) = true ∧
  _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get X.regs) = 0#1 ∧
  _get_EDSCR_Type_HDE (Register._EDSCR.get X.regs) = 0#1 ∧
  (Register.PSTATE.get X.regs).EL = EL0 ∧
  featureAt X.regs .FEAT_TME = false ∧
  featureAt X.regs .FEAT_MTE2 = false ∧
  featureAt X.regs .FEAT_MTE_STORE_ONLY = false ∧
  Register.SPESampleInFlight.get X.regs = false ∧
  isNS (Mem.security0 X.regs) = true ∧
  featureAt X.regs .FEAT_AA32EL1 = false ∧ featureAt X.regs .FEAT_AA32EL2 = false ∧
    featureAt X.regs .FEAT_AA32EL3 = false ∧
  featureAt X.regs .FEAT_AA64EL0 = true ∧
  X.regs.PSTATE.nRW = 0#1

set_option maxHeartbeats 4000000 in
private theorem scope_st : ScopeFacts st := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem scope_stT : ScopeFacts (stB true) := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem scope_stF : ScopeFacts (stB false) := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem ctrl_st : CtrlFacts st := by decide +kernel

private theorem translate_epd {c : Cfg} (h : (c.epd || c.e0pd) = true) (m : PhysMem) (a : Access)
    (va : BitVec 64) :
    translate c m a va =
      ({ reads := [], «leaf» := none, alts := [{ outcome := .fault .translation 0, update := none }],
         residuals := [] } : Result) := by
  unfold translate
  have h' : (c.epd || c.vaOutOfRange a va || c.e0pd) = true := by
    cases he : c.epd <;> cases hz : c.e0pd <;> simp_all
  rw [if_pos h']

private theorem scopeAt {X : State} (hX : ScopeFacts X) (va : BitVec 64) (acc : AccessDescriptor)
    (hel : acc.el = EL0) (hra : Leak.Rel2.isReleaseAccType acc) :
    ∃ c : Cfg, (c.epd || c.e0pd) = true ∧ InScope X va acc c := by
  obtain ⟨hlo, hhi, hEL, hnRW, haa64, hnoA32, hcur, hspe, hgen, hhalt, hmde⟩ := hX
  have hhalf : halfOk X va = true := by
    cases h55 : va.getLsbD 55
    · unfold halfOk at hlo ⊢
      rw [cfgAt_sameVARange X va 0#64 (by rw [h55]; decide)]; exact hlo
    · unfold halfOk at hhi ⊢
      rw [cfgAt_sameVARange X va 0xFFFF000000000000#64 (by rw [h55]; decide)]; exact hhi
  unfold halfOk at hhalf
  cases hc : cfgAt X va with
  | none => rw [hc] at hhalf; cases hhalf
  | some c =>
    rw [hc] at hhalf
    simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at hhalf
    obtain ⟨⟨hepd, hgpr⟩, hsimd⟩ := hhalf
    refine ⟨c, hepd, {
      cfg := hc
      el0 := hel
      nonsecure := hra.2.1
      kind := ?_
      plain := hra.2.2
      s1on := ?_
      execEL0 := hEL
      aarch64 := hnRW
      aa64el0 := haa64
      noA32 := hnoA32
      curSS := by rw [hra.2.1]; exact of_isSomeNS hcur
      noSPE := hspe
      debugQuiet := ?_
      descMem := ?_ }⟩
    · rcases hra.1 with h | h
      · exact .inl h
      · exact .inr (.inr h)
    · rcases hra.1 with h | h <;> rw [h]
      · exact hgpr
      · exact hsimd
    · rcases hgen with h | h
      · exact ⟨⟨true, h, .inr hmde⟩, hhalt⟩
      · exact ⟨⟨false, h, .inr hmde⟩, hhalt⟩
    · rw [translate_epd hepd]
      intro a ha
      cases ha

private theorem allFault_of_scope {X : State} (hX : ScopeFacts X) {u : State} (hr : u.regs = X.regs)
    (hm : u.mem = X.mem) {va : BitVec 64} {acc : AccessDescriptor} {al : Bool} {size : Int}
    {ad : AddressDescriptor} {m : State} (hel : acc.el = EL0) (hra : Leak.Rel2.isReleaseAccType acc)
    (ht : AArch64_TranslateAddress va acc al size u = .ok ad m) :
    IsFault ad = true ∧
      ∀ e ∈ Leak.eventDelta u m, ∀ pa n v k tag, e = .memRead pa n v k tag → pa >>> 16 ≠ GIC_BASE.toNat := by
  obtain ⟨c, hepd, scope0⟩ := scopeAt hX va acc hel hra
  have scope := inScope_same_regs_mem scope0 hr hm
  obtain ⟨a, t, eqn, alt, hmem, es, agree, frame, accesses, _⟩ :=
    Exception.translateAddress_with_fault_shape scope al size
  rw [ht] at eqn
  cases eqn
  have hmem' := hmem
  rw [translate_epd hepd] at hmem'
  cases List.mem_singleton.mp hmem'
  have base : leafBase acc (translate c (memOf u) (accessOf acc al) va) u = u := by
    unfold leafBase; rw [translate_epd hepd]
  rw [base] at frame
  refine ⟨?_, ?_⟩
  · have hcode := agree.2.1
    unfold IsFault
    rw [hcode]
    rfl
  · rw [Leak.eventDelta_of_append frame.2.2.1]
    exact Leak.walk_no_gic scope al hmem accesses

private theorem allFault : Leak.Rel2.AllFaultAt st := by
  intro u va acc al size ad m hm hr hel hra ht
  rcases hr with hr | ⟨b, hr⟩
  · exact allFault_of_scope scope_st hr hm hel hra ht
  · cases b
    · exact allFault_of_scope scope_stF hr hm hel hra ht
    · exact allFault_of_scope scope_stT hr hm hel hra ht

public section

/-- The release controls hold at the witness. -/
theorem ctrl : Leak.Rel2.DataMemCtrl st := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hsec, ha1, ha2, ha3, haa64, hnrw⟩ := ctrl_st
  have hng := Leak.Rel2.noGic_of_allFault allFault
  exact ⟨h1, h2, of_isSomeEL20 h3, h4, h5, h6, h7, h8, h9, h10,
    fun u va acc al sz ad m hm hr hel hra ht hnf _ _ _ => (hng.1 u va acc al sz ad m hm hr hel hra ht hnf).elim,
    fun u va acc al sz ad m hm hr hel hra ht hnf _ _ _ => (hng.1 u va acc al sz ad m hm hr hel hra ht hnf).elim,
    hng.2, of_isNS hsec, ⟨ha1, ha2, ha3⟩, haa64, fun h => absurd h (by rw [h2]; decide), hnrw⟩

/-- **GB10 non-vacuity of `Rel2.DataMemRelease`.** -/
theorem dataMemRelease : Leak.Rel2.DataMemRelease st :=
  Leak.Rel2.dataMemRelease_of_allFault ctrl allFault

/-- Negative control: the unmodified VHE witness does not disable its lower-half walk, so the all-fault argument
depends on `TCR_EL2.EPD0`. -/
theorem lowerHalf_walks_without_epd0 :
    (cfgAt (vheWitness (-1)) 0#64).any (fun c => c.epd || c.e0pd) = false := by
  decide +kernel

/-- Negative control: the Rel2 release descriptor class excludes a transactional access. -/
theorem release_excludes_transactional (acc : AccessDescriptor) (h : acc.transactional = true) :
    ¬ Leak.Rel2.isReleaseAccType acc := fun hr => by
  have := hr.2.2.1; rw [h] at this; cases this

end

end IsaWitness.Chip.GB10.DataMemReleaseRel2Witness
