/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Debug.Defs.ProfilingConfig
import IsaWitness.ModelIface.Arch.Debug.Defs.ProfilingConfig
public import IsaWitness.ModelIface.Arch.Debug.Internal.OffStmt

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! The non-Realm EL0 SPE query, including the owner and buffer checks that precede the EL0 enables.
  -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime
open IsaWitness.Std.BtiStep (bumpsState bumpsState_regs)
open IsaWitness.Std.Exception.Drive (Same Keeps)

namespace IsaWitness.Std.Debug
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section

private theorem bumpedSame (sites : List Nat) (s : State) : Same s (bumpsState sites s) := by
  induction sites generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons site rest ih => exact ih (bumpState site s)

private theorem drawSecurity_run (l : ChoiceLabel) (s : State) :
    ∃ v, undefined_SecurityState l () s = .ok v s :=
  ⟨_, rfl⟩

omit hMF in
private def ownerSecurity (r : Regs) : SecurityState :=
  if (_get_MDCR_EL3_Type_NSPB (r.bank_BitVec_64 .MDCR_EL3))[1]
  then .SS_NonSecure else .SS_Secure

omit hMF in
private def ownerSites (r : Regs) : List Nat :=
  if (ownerSecurity r == .SS_Secure) && featureAt r .FEAT_SEL2
  then [583, 584, 585, 490, 487, 488] else [583, 584, 585]

omit hMF in
private def ownerEl (r : Regs) : BitVec 2 :=
  if ((ownerSecurity r == .SS_NonSecure) ||
      (featureAt r .FEAT_SEL2 && (_get_SCR_EL3_Type_EEL2 (r.bank_BitVec_64 .SCR_EL3) == 1#1))) &&
      (_get_MDCR_EL2_Type_E2PB (r.bank_BitVec_64 .MDCR_EL2) == 0#2)
  then EL2 else EL1

-- CORE: With RME absent, NSPB selects Secure or Non-secure. E2PB is effective
-- only when EL2 is enabled in the selected security state.
private theorem profilingBufferOwner_run (s : State) (h : HostProfilingContext s.regs) :
    ProfilingBufferOwner () s =
      .ok (ownerSecurity s.regs, ownerEl s.regs) (bumpsState (ownerSites s.regs) s) := by
  obtain ⟨v, hd⟩ := drawSecurity_run (nextLabel 583 s) (bumpState 583 s)
  have hR := h.noRme
  have h3 : haveEL s.regs (3#2) = true := h.el3
  have h2 : haveEL s.regs (2#2) = true := h.el2
  have h32 : featureAt s.regs .FEAT_AA32EL3 = false := h.noAArch32Above.2.2
  rcases bit2_cases (_get_MDCR_EL3_Type_NSPB (s.regs.bank_BitVec_64 .MDCR_EL3))
    with e | e | e | e <;>
    cases hs : featureAt s.regs .FEAT_SEL2 <;>
    simp (config := {decide := true}) [ProfilingBufferOwner, bind, EStateM.bind, occLabel_run, hd,
        haveEL_run, h3, h2,
      HaveRME, feature_run, hR, PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get, pure, EStateM.pure, sail_ite_apply, PreSail.readReg_apply,
      bump_regs, isSecureEL2Enabled_run, isSecureEL2Enabled, hs, ownerSecurity, e,
      ownerEl, ownerSites, elUsing, isSecureBelowEL3, elK, haveAArch32EL, h32,
      bumpsState, EL0, EL1, EL2, EL3, bne]
  all_goals
    by_cases he : _get_SCR_EL3_Type_EEL2 (s.regs.bank_BitVec_64 .SCR_EL3) = 1#1 <;>
      simp [he]

private theorem hostElUsing_run (s : State) (h : HostProfilingContext s.regs)
    (el : BitVec 2) (hne : el ≠ EL0) :
    ELUsingAArch32 el s = .ok false (bumpsState [490, 487, 488] s) := by
  have h32 := haveAArch32EL_false s.regs h.noAArch32Above el hne
  rw [elUsing_run _ _ hne]
  simp [elUsing, isSecureBelowEL3, h.el3, elK, h32, bump_regs, bumpsState]

omit hMF in
private def bufferEnabled (r : Regs) : Bool :=
  (ownerSecurity r == .SS_NonSecure) &&
    (_get_PMBLIMITR_EL1_Type_E (r.bank_BitVec_64 .PMBLIMITR_EL1) == 1#1) &&
    (_get_PMBSR_EL1_Type_S (r.bank_BitVec_64 .PMBSR_EL1) == 0#1)

omit hMF in
private def bufferSites (r : Regs) : List Nat :=
  if featureAt r .FEAT_SPE then [586, 587] ++ ownerSites r ++ [588, 589, 490, 487, 488]
  else [586, 587]

private theorem bufferEnabled_run (s : State) (h : HostProfilingContext s.regs) :
    ProfilingBufferEnabled () s =
      .ok (featureAt s.regs .FEAT_SPE && bufferEnabled s.regs) (bumpsState (bufferSites s.regs) s)
          := by
  obtain ⟨v, hd⟩ := drawSecurity_run (nextLabel 587 (bumpState 586 s))
    (bumpState 587 (bumpState 586 s))
  let u := bumpState 587 (bumpState 586 s)
  have hOwn : ProfilingBufferOwner () u =
      .ok (ownerSecurity s.regs, ownerEl s.regs) (bumpsState (ownerSites s.regs) u) :=
    profilingBufferOwner_run u h
  have hne : ownerEl s.regs ≠ EL0 := by
    unfold ownerEl
    split <;> decide
  have hArch (t : State) (hr : t.regs = s.regs) :
      ELUsingAArch32 (ownerEl s.regs) t = .ok false (bumpsState [490, 487, 488] t) :=
    hostElUsing_run t (hr.symm ▸ h) _ hne
  have hNs := h.ns
  have hR := h.noRme
  cases hFeat : featureAt s.regs .FEAT_SPE <;>
    cases hsec : (_get_MDCR_EL3_Type_NSPB (s.regs.bank_BitVec_64 .MDCR_EL3))[1] <;>
    simp (config := {decide := true}) [ProfilingBufferEnabled, bind, EStateM.bind, occLabel_run, hd,
      HaveStatisticalProfiling, feature_run, hFeat, PreSail.undefined_bitvector_at,
          PreSail.undefined_bool_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
      sail_ite_apply, PreSail.readReg_apply, hOwn, u, HaveRME, hR, bump_regs, bumpsState_regs,
      hArch, hNs, ownerSecurity, hsec, bufferEnabled, bufferSites]
  all_goals
    by_cases he : _get_PMBLIMITR_EL1_Type_E (s.regs.bank_BitVec_64 .PMBLIMITR_EL1) = 1#1 <;>
      simp (config := {decide := true}) [he, bumpsState, List.foldl_append, bne]

private theorem hostEl2Enabled_run (s : State) (h : HostProfilingContext s.regs) :
    EL2Enabled () s = .ok true (bumpState 490 s) := by
  have h2 : SimdAccess.hasEL2 s.regs = true := (SimdAccess.haveEL2_eq _ h.noAArch32Above) ▸ h.el2
  have h3 : SimdAccess.hasEL3 s.regs = true := (SimdAccess.haveEL3_eq _ h.noAArch32Above) ▸ h.el3
  have nsBit : _get_SCRType_NS (Mk_SCRType (Register.SCR_EL3.get s.regs)) = 1#1 := h.ns
  have ns : SimdAccess.nonSecure s.regs = true := beq_iff_eq.mpr nsBit
  rw [SimdAccess.el2Query_run _ h.noAArch32Above h.aa64el0]
  simp [SimdAccess.el2At, SimdAccess.el2Sites, h2, h3, ns, bumpsState]

private theorem hostSecurity0_run (s : State) (h : HostProfilingContext s.regs) :
    SecurityStateAtEL EL0 s = .ok .SS_NonSecure (bumpsState [503, 490, 487, 488] s) := by
  have valid : SecurityEncodingValid s.regs := fun yes =>
    False.elim (Bool.noConfusion (yes.symm.trans h.noRme))
  have hNS : _get_SCR_EL3_Type_NS (Register.SCR_EL3.get s.regs) = 1#1 := h.ns
  have h32 := haveAArch32EL_false s.regs h.noAArch32Above EL3 el3_ne
  rw [Mem.securityStateAtEL0_run _ h.noAArch32Above valid]
  simp [Mem.security0, Mem.security0State, h.noRme, h.el3, hNS, elUsing,
    isSecureBelowEL3, elK, h32, bump_regs, bumpsState, h.ns]

private theorem ownerEl_cases (r : Regs) : ownerEl r = EL1 ∨ ownerEl r = EL2 := by
  unfold ownerEl
  split <;> simp

private theorem keepsBumps {q : SailM Bool} {s : State} {sites : List Nat}
    (run : q s = .ok false (bumpsState sites s)) : Keeps q s false :=
  let same := bumpedSame sites s
  ⟨_, run, same.1, same.2.1, same.2.2.1, same.2.2.2⟩

open Lean.Parser.Tactic in
local macro "simpSpe" "[" facts:(simpStar <|> simpErase <|> simpLemma),* "]" : tactic => do
  let arguments : Lean.Syntax.TSepArray [`Lean.Parser.Tactic.simpStar,
      `Lean.Parser.Tactic.simpErase, `Lean.Parser.Tactic.simpLemma] "," :=
    ⟨facts.elemsAndSeps⟩
  `(tactic| simp (config := {decide := true}) [StatisticalProfilingEnabled,
    StatisticalProfilingEnabled__1, bind, EStateM.bind, PreSail.readReg_apply,
    Register.PSTATE_get, occLabel_run, HaveStatisticalProfiling, feature_run, bump_regs,
    PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
    EStateM.get, pure, EStateM.pure, sail_ite_apply, bumpsState_regs, $arguments,*])

-- CORE: The buffer and owner gates are checked before the EL0 enable. A VHE host
-- with TGE set selects PMSCR_EL2.E0HSPE only after passing both gates.
/-- With the buffer disabled or the host's EL0 enable off, the SPE query
returns false from every state with the same architectural state. -/
theorem statisticalProfilingEnabled_off (s : State) (context : HostProfilingContext s.regs)
    (off : _get_PMBLIMITR_EL1_Type_E (s.regs.bank_BitVec_64 .PMBLIMITR_EL1) = 0#1 ∨
      _get_PMSCR_EL2_Type_E0HSPE (s.regs.bank_BitVec_64 .PMSCR_EL2) = 0#1) :
    Answers (StatisticalProfilingEnabled ()) s false := by
  intro t same
  have h : HostProfilingContext t.regs := same.1.symm ▸ context
  have off' : _ := same.1.symm ▸ off
  have h0 := h.el0
  let start := bumpState 591 (bumpState 590 t)
  obtain ⟨v, hd⟩ := drawSecurity_run (nextLabel 591 (bumpState 590 t)) start
  have hArch : UsingAArch32 () start = .ok false start :=
    usingAArch32_run start h.aarch64 h.aa64el0
  have hBuf : ProfilingBufferEnabled () start =
      .ok (featureAt t.regs .FEAT_SPE && bufferEnabled t.regs)
        (bumpsState (bufferSites t.regs) start) := bufferEnabled_run start h
  cases hFeat : featureAt t.regs .FEAT_SPE
  · apply keepsBumps (sites := [590, 591])
    simpSpe [h0, start, hd, hFeat, bumpsState]
  cases hEnabled : bufferEnabled t.regs
  · apply keepsBumps (sites := [590, 591] ++ bufferSites t.regs)
    simpSpe [h0, start, hd, hFeat, hArch, hBuf, hEnabled]
    rfl
  have ownerNS : (ownerSecurity t.regs == .SS_NonSecure) = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hEnabled).1).1
  have hBit : _get_PMSCR_EL2_Type_E0HSPE (t.regs.bank_BitVec_64 .PMSCR_EL2) = 0#1 := by
    rcases off' with disabled | disabled
    · simp [bufferEnabled, disabled] at hEnabled
    · exact disabled
  have hOwner : ownerSecurity t.regs = .SS_NonSecure := by
    unfold ownerSecurity at ownerNS ⊢
    split at ownerNS
    · simp_all
    · exact False.elim (Bool.noConfusion (show false = true from ownerNS))
  have hTge := h.tge
  have hEL2 (u : State) (hr : u.regs = t.regs) :
      EL2Enabled () u = .ok true (bumpState 490 u) := hostEl2Enabled_run u (hr.symm ▸ h)
  have hOwn (u : State) (hr : u.regs = t.regs) :
      ProfilingBufferOwner () u =
        .ok (ownerSecurity t.regs, ownerEl t.regs) (bumpsState (ownerSites t.regs) u) := by
    simpa only [hr] using profilingBufferOwner_run u (hr.symm ▸ h)
  have hSec (u : State) (hr : u.regs = t.regs) :
      SecurityStateAtEL (0#2) u = .ok .SS_NonSecure (bumpsState [503, 490, 487, 488] u) :=
    hostSecurity0_run u (hr.symm ▸ h)
  rcases ownerEl_cases t.regs with hel | hel
  · apply keepsBumps (sites := [590, 591] ++ bufferSites t.regs ++ [490] ++ ownerSites t.regs)
    simpSpe [h0, start, hd, hFeat, hArch, hBuf, hEnabled, hEL2, hOwn, hSec,
      hTge, hOwner, hel, EL0, EL1, EL2, EL3, bne]
    simp [bumpsState, List.foldl_append]
  · apply keepsBumps (sites := [590, 591] ++ bufferSites t.regs ++ [490] ++ ownerSites t.regs ++
      [503, 490, 487, 488, 592])
    simpSpe [h0, start, hd, hFeat, hArch, hBuf, hEnabled, hEL2, hOwn, hSec,
      hTge, hOwner, hel, hBit, EL0, EL1, EL2, EL3, bne] <;>
      simp [bumpsState, List.foldl_append]


end
end IsaWitness.Std.Debug
