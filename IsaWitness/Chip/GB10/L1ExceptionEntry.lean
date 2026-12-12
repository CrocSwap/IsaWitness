/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.CycleEntryNoME
public import IsaWitness.Chip.GB10.CycleInterruptNoME
public import IsaWitness.Std.Release.Card.Internal.L1Card
public import IsaWitness.Chip.GB10.ReleaseBttCatalogue
import all IsaWitness.Chip.GB10.ReleaseBttCatalogue
public import IsaWitness.Chip.GB10.ReleaseDecodeReceipts
import all IsaWitness.Chip.GB10.ReleaseDecodeReceipts
public import IsaWitness.Chip.GB10.ReleaseProjection
import all IsaWitness.Chip.GB10.ReleaseProjection
public import IsaWitness.Chip.GB10.ReleaseOutcomeCatalogue
import all IsaWitness.Chip.GB10.ReleaseOutcomeCatalogue
public import IsaWitness.Chip.GB10.ReleaseSelectedCycle
import IsaWitness.Std.Arch.Exception.RoutedFootprint

public section
open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Chip

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- Both complete-entry obligations of the GB10 release, under the execution
phase, the matching chip profile, and the approved instruction-fetch backing. -/
theorem gb10_completeExceptionEntry_noME {I : State → Prop}
    (phase : ∀ s, I s → CycleExecReady s)
    (profile : ∀ s, I s → ∃ f, UserReady f s ∧ MatchesChipFull gb10 s.regs)
    (fetchMem : ∀ s, I s → FetchScope s → ∃ c, cfgAt s s.regs._PC = some c ∧
      (∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
        ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp → attrs.device = false) ∧
      ReleaseFetchBacking gb10 s c) :
    ExcEntryNoME I ∧ IntEntryNoME I :=
  ⟨gb10_excEntryNoME phase profile fetchMem, gb10_intEntryNoME phase profile⟩

private theorem releaseForms_covered {indices : List Nat}
    (checked : gb10ReleaseForms.all (fun form => decide (form.ctorIdx ∈ indices)) = true) :
    ∀ form ∈ gb10ReleaseForms, form.ctorIdx ∈ indices :=
  fun form inRelease => of_decide_eq_true (List.all_eq_true.mp checked form inRelease)

def completeDecodeNoME : Option L1.Evidence :=
  if checked : gb10ReleaseForms.all (fun form => decide
      (form.ctorIdx ∈ releaseDecodeReceipts.map (fun row => row.1.ctorIdx))) = true then
    let covered : ∀ form ∈ gb10ReleaseForms, ∃ certified proof,
        (certified, proof) ∈ releaseDecodeReceipts ∧ certified.ctorIdx = form.ctorIdx := by
      intro form inRelease
      obtain ⟨⟨certified, proof⟩, receipt, same⟩ :=
        List.mem_map.mp (releaseForms_covered checked form inRelease)
      exact ⟨certified, proof, receipt, same⟩
    some ⟨_, covered⟩
  else none

def completeBranchDecode : Option L1.Evidence :=
  if checked : gb10ReleaseForms.all (fun form =>
      decide (form.ctorIdx ∈ gb10BranchDecodeForms.map Form.ctorIdx)) = true then
    some ⟨_, And.intro (releaseForms_covered checked) (@gb10_selectedDecodeKeepsBtt)⟩
  else none

private theorem releaseOutcomeForms_covered (empty : releaseOutcomePending = []) :
    ∀ form ∈ gb10ReleaseForms, form.ctorIdx ∈ gb10ReleaseOutcomeRows.map (fun row => row.form.ctorIdx) := by
  intro form inRelease
  by_cases present : form.ctorIdx ∈ gb10ReleaseOutcomeRows.map (fun row => row.form.ctorIdx)
  · exact present
  have filtered : form ∈ gb10ReleaseForms.filter
      (fun f => !(gb10ReleaseOutcomeRows.map (fun row => row.form.ctorIdx)).contains f.ctorIdx) :=
    List.mem_filter.mpr ⟨inRelease, by simp [present]⟩
  rw [gb10_release_outcome_audit.2.2.1, empty] at filtered
  exact (List.not_mem_nil filtered).elim

def completeSelectedCycle : Option L1.Evidence :=
  if empty : releaseOutcomePending.isEmpty = true then
    some ⟨_, And.intro (releaseOutcomeForms_covered (List.isEmpty_iff.mp empty)) (@gb10_release_selected_cycle_debugOff gb10ReleaseOutcomeRows)⟩
  else none

/-- The release card attaches the checked GB10 form and exception-entry proofs. -/
def releaseL1Card : IsaWitness.Std.L1.Card :=
  { IsaWitness.Std.L1.current with
    forms := (IsaWitness.Std.L1.current.forms.map fun row =>
      if row.key = IsaWitness.Std.L1.releaseDecodeNoMEKey then
        { row with evidence := completeDecodeNoME }
      else if row.key = "per-form decode-execute keeps Branchtypetaken != RESET at EL0 (hDec of bttPreserved_at)" then
        { row with evidence := completeBranchDecode }
      else row) ++ [
      ⟨"checked decoder branch-state preservation at the release latch",
        some ⟨_, @gb10_selectedDecodeKeepsBtt⟩⟩] ++
      releaseDecodeReceipts.map (fun (form, evidence) => ⟨"NoME: " ++ form.name, some evidence⟩),
    cycle := IsaWitness.Std.L1.current.cycle ++ [
      ⟨"GB10 cycle uses lawful Sail reals (the standard Rat instance satisfies SailReal.Laws)",
        some ⟨_, gb10_release_real_scope_inhabited⟩⟩,
      -- Decision-named S3 residuals (decision 136): open hypotheses of `s3_partTaken_final_scoped` and its scope (`LandScopeQ`), listed so a card reader
      -- sees them. Each row stays `none` until its gap discharges the hypothesis.
      ⟨"EL0 DC/IC by-VA operations (14 leaves, DcVa.dcByVa_sysLeafOK, proved): under the DC/IC translation " ++
        "contract (DcVa.DcTranslateContract, decisions 170/194): every outcome of building the DC/IC access " ++
        "descriptor and translating the VA keeps the invariant, is a non-IFETCH translation fault that keeps the " ++
        "registers and tags, or is an allowed exception. Named until Translate.InScope covers the DC/IC access " ++
        "types (plan 2.6a)", none⟩,
      ⟨"EL0 DC ZVA (DcVa.zva_sysLeafOK, proved; s3_partTaken_final_scoped_v2, residual DcLeavesResV2, decisions " ++
        "195/264/270): under the DCZero translation contract (DcVa.DcZeroTranslateContract): every outcome of " ++
        "translating the aligned DCZID block with the EL0 DC ZVA access descriptor keeps the invariant, is a " ++
        "non-IFETCH translation fault that keeps the registers and tags, or is an allowed exception. Named until " ++
        "Translate.InScope covers the DCZero access type (plan 2.6a); non-vacuity: DcVa.dcZeroDesc_sat", none⟩,
      ⟨"EL0 DC ZVA store frame (DcVa.ZvaStoreFrame, decisions 264/270): an ok, non-faulting translation of the " ++
        "aligned DCZID block puts every zeroed byte off the UART page and in the page of an ok non-fetch write " ++
        "translation from the instruction start, so the zeroing keeps the taken-path memory frame. Named until " ++
        "plan 2.6a; non-vacuity: DcVa.dcZeroDesc_sat", none⟩,
      ⟨"system-register/instruction and memory-access callees never raise SEE (model text: Error_See only in decode_*); proof pending",
        none⟩,
      ⟨"System PMU EL0 access off: FEAT_SPMU = false ∨ MDSCR_EL1.EnSPM = 0 (EL1 kernel configuration; " ++
        "unmeasured on GB10 unless ID_AA64DFR1_EL1 decides SPMU)", none⟩,
      ⟨"FP-kernel/LDP heavy forms (~77, listed in HeavyFormsSeeFree) raise only Undefined/ExceptionTaken/" ++
        "Unpredictable; proof pending FP-library summary lemmas", none⟩,
      ⟨"EL0 system-register access (SysRegDispatchRes): per-register handlers proved for 1563 of 1610 roots " ++
        "(ledger committed); the top-level SysRegRead/Write wrapper composition and 47 handlers are pending", none⟩,
      ⟨"census-slow forms (listed in CensusSlow): the census obligation of each such form holds; proof pending " ++
        "(the exact obligation does not build under 200 s)", none⟩,
      ⟨"Per-form call arguments satisfy the current PartTakenQ (strengthened clauses of decisions 124/136/138/143); " ++
        "proved for the old Q (ExcArgsOK), strengthened conjuncts pending (CensusSlow.q_X)", none⟩,
      ⟨"EL3 trap configuration (decisions 172/177, S3HypBase.el3SysTrapRes0 from Gb10CptrEl3EsmRes0 / " ++
        "Gb10ScrPienRes0): CPTR_EL3.ESM = 0 and SCR_EL3.PIEn = 0 on GB10 (EL3 firmware configuration; unmeasured, " ++
        "EL3 registers are not readable from EL1/EL2)", none⟩,
      ⟨"SCOPE (D167): runs whose instruction program makes a defect call (LDXP/LDAXP with Rt = Rt2 at sz=1: the " ++
        "overlapping-register CONSTRAINED UNPREDICTABLE draw reaches an UNKNOWN value) are outside scope (run " ++
        "hypothesis CallArgs LandScopeQ). Post-land fix: model the UNKNOWN as an arbitrary value, not a defect.", none⟩,
      ⟨"SCOPE (D173): runs whose instruction program makes an IMPLEMENTATION DEFINED system instruction call " ++
        "(SYS/SYSL/SYSP with op0 = 01 and CRn = C11 or C15; SysImpScope) are outside scope (run hypothesis CallArgs " ++
        "LandScopeQ). Their effect is IMPLEMENTATION DEFINED in the model.", none⟩,
      ⟨"SCOPE (D195): DC GVA/GZVA: the model does not gate them on FEAT_MTE2 (architecturally UNDEFINED without " ++
        "MTE2; GB10 has no MTE per the 2026-12-11 boot log); runs executing them are out of scope (SYS with op0 = 01, " ++
        "op1 = 3, CRn = C7, CRm = C4, op2 = 3 or 4; SysTagZeroScope; run hypothesis CallArgs LandScopeQ).", none⟩],
    userView := IsaWitness.Std.L1.current.userView.map fun row =>
      if row.key = "projected per-form effect completeness" then
        { row with evidence := some ⟨_, @gb10_release_projectedEffects⟩ }
      else row,
    exception := IsaWitness.Std.L1.current.exception.map fun row =>
      if row.key = IsaWitness.Std.L1.completeExceptionEntryNoMEKey then
        { row with evidence := some ⟨_, @gb10_completeExceptionEntry_noME⟩ }
      else if row.key = "TakeException footprint restoration" then
        { row with evidence := some ⟨_, Exception.Iesb.routed_footprintRestore⟩ }
      else if row.key = "no step throws an SError (NoSErrorStep, hypothesis of cycle_noModelError)" then
        { row with evidence := completeSelectedCycle }
      else row,
    debug := IsaWitness.Std.L1.current.debug.map fun row =>
      if row.key = "complete per-cycle off-frame coverage" then
        { row with evidence := completeSelectedCycle }
      else row }


/-- **Acceptance check (3), in the card module (cleanup 1.5).** The three overrides of `releaseL1Card` are `some`: the
release forms are covered by the decode receipts, by the branch-decode forms, and no outcome row is pending. Checked by
the kernel; the catalogue lists are read through `import all`, so a reader of the card does not need their bodies. -/
theorem releaseL1Card_overrides_some :
    completeDecodeNoME.isSome = true ∧ completeBranchDecode.isSome = true ∧ completeSelectedCycle.isSome = true := by
  decide +kernel

end IsaWitness.Chip.GB10
end
