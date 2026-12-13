/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Debug.Internal.OffStmt

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! The EL0 SPE query is off whenever the profiling buffer is disabled (`PMBLIMITR_EL1.E = 0`), in
either
security state and whatever `HCR_EL2.TGE` is. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime
open IsaWitness.Std.BtiStep (bumpsState bumpsState_regs)
open IsaWitness.Std.Exception.Drive (Same Keeps)

namespace IsaWitness.Std.Debug
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section

omit hMF in
/-- AArch64 EL0 with EL2 and EL3 present, no AArch32 above EL0 and no Realm state: the context
needed to run the
profiling buffer queries, without a security-state or `TGE` premise. -/
private structure BufferContext (r : Regs) : Prop where
  el0 : r.PSTATE.EL = EL0
  aarch64 : r.PSTATE.nRW = 0#1
  aa64el0 : featureAt r .FEAT_AA64EL0 = true
  noAArch32Above : noAArch32Above r
  noRme : featureAt r .FEAT_RME = false
  el3 : haveEL r EL3 = true
  el2 : haveEL r EL2 = true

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
private theorem profilingBufferOwner_run (s : State) (h : BufferContext s.regs) :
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

private theorem hostElUsing_run (s : State) (h : BufferContext s.regs)
    (el : BitVec 2) (hne : el ≠ EL0) :
    ELUsingAArch32 el s = .ok false (bumpsState [490, 487, 488] s) := by
  have h32 := haveAArch32EL_false s.regs h.noAArch32Above el hne
  rw [elUsing_run _ _ hne]
  simp [elUsing, isSecureBelowEL3, h.el3, elK, h32, bump_regs, bumpsState]

omit hMF in
private def bufferSites (r : Regs) : List Nat :=
  if featureAt r .FEAT_SPE then [586, 587] ++ ownerSites r ++ [588, 589, 490, 487, 488]
  else [586, 587]

private theorem bufferOff_run (s : State) (h : BufferContext s.regs)
    (off : _get_PMBLIMITR_EL1_Type_E (s.regs.bank_BitVec_64 .PMBLIMITR_EL1) = 0#1) :
    ProfilingBufferEnabled () s = .ok false (bumpsState (bufferSites s.regs) s) := by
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
  have hR := h.noRme
  cases hFeat : featureAt s.regs .FEAT_SPE <;>
    simp (config := {decide := true}) [ProfilingBufferEnabled, bind, EStateM.bind, occLabel_run, hd,
      HaveStatisticalProfiling, feature_run, hFeat, PreSail.undefined_bitvector_at,
          PreSail.undefined_bool_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
      sail_ite_apply, PreSail.readReg_apply, hOwn, u, HaveRME, hR, bump_regs, bumpsState_regs,
      hArch, off, bufferSites]
  all_goals simp (config := {decide := true}) [bumpsState, List.foldl_append, bne]

private theorem keepsBumps {q : SailM Bool} {s : State} {sites : List Nat}
    (run : q s = .ok false (bumpsState sites s)) : Keeps q s false :=
  let same := bumpedSame sites s
  ⟨_, run, same.1, same.2.1, same.2.2.1, same.2.2.2⟩

end

public noncomputable section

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

-- CORE: The buffer gate precedes the owner, TGE and EL0-enable checks, so a disabled buffer answers
-- false.
/-- With the profiling buffer disabled, the SPE query returns false from every state with the same
architectural
state. -/
theorem statisticalProfilingEnabled_bufferOff (s : State) (el0 : s.regs.PSTATE.EL = EL0)
    (aarch64 : s.regs.PSTATE.nRW = 0#1) (aa64el0 : featureAt s.regs .FEAT_AA64EL0 = true)
    (noA32 : noAArch32Above s.regs) (noRme : featureAt s.regs .FEAT_RME = false)
    (el3 : haveEL s.regs EL3 = true) (el2 : haveEL s.regs EL2 = true)
    (off : _get_PMBLIMITR_EL1_Type_E (s.regs.bank_BitVec_64 .PMBLIMITR_EL1) = 0#1) :
    Answers (StatisticalProfilingEnabled ()) s false := by
  have context : BufferContext s.regs := ⟨el0, aarch64, aa64el0, noA32, noRme, el3, el2⟩
  intro t same
  have h : BufferContext t.regs := same.1.symm ▸ context
  have off' : _get_PMBLIMITR_EL1_Type_E (t.regs.bank_BitVec_64 .PMBLIMITR_EL1) = 0#1 := same.1.symm
      ▸ off
  have h0 := h.el0
  let start := bumpState 591 (bumpState 590 t)
  obtain ⟨v, hd⟩ := drawSecurity_run (nextLabel 591 (bumpState 590 t)) start
  have hArch : UsingAArch32 () start = .ok false start :=
    usingAArch32_run start h.aarch64 h.aa64el0
  have hBuf : ProfilingBufferEnabled () start = .ok false (bumpsState (bufferSites t.regs) start) :=
    bufferOff_run start h off'
  cases hFeat : featureAt t.regs .FEAT_SPE
  · apply keepsBumps (sites := [590, 591])
    simpSpe [h0, start, hd, hFeat, bumpsState]
  · apply keepsBumps (sites := [590, 591] ++ bufferSites t.regs)
    simpSpe [h0, start, hd, hFeat, hArch, hBuf]
    simp [bumpsState, List.foldl_append]

end

end IsaWitness.Std.Debug
