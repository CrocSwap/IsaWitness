/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.TranslateScope
public import IsaWitness.Std.Arch.Exception.Internal.TranslateFault
public import IsaWitness.Std.UserView.Fetch.Internal.Fetch
import IsaWitness.Chip.GB10.L1ContextWitnesses
import IsaWitness.Chip.GB10.OffWitness

public section

open Sail ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.UserView
open IsaWitness.Chip.GB10.TranslateScope

namespace IsaWitness.Chip.GB10

set_option autoImplicit false
set_option maxRecDepth 20000

private theorem fetchFaultAcc_isSome : (ifetchAcc scopeState).isSome = true := by
  decide +kernel

/-- The descriptor from the actual IFETCH constructor on the zero-PTE GB10 fixture. -/
noncomputable def fetchFaultAcc : AccessDescriptor := (ifetchAcc scopeState).get fetchFaultAcc_isSome

theorem fetchFaultAcc_eq : ifetchAcc scopeState = some fetchFaultAcc :=
  (Option.some_get _).symm

theorem fetchFaultAccess : accessOf fetchFaultAcc true = fetchAccess := by
  obtain ⟨a, _, _, rfl, _, access, _, _⟩ := ifetchAcc_run fetchFaultAcc_eq
  exact access

private theorem fetchFaultReads :
    (translate scopeCfg (memOf scopeState) (accessOf fetchFaultAcc true) 0#64).reads = [0] := by
  rw [fetchFaultAccess, memOf_scope]
  decide +kernel

theorem gb10_fetchFault_inScope : InScope scopeState 0#64 fetchFaultAcc scopeCfg where
  cfg := scopeCfg_eq
  el0 := by decide +kernel
  nonsecure := by
    have h : isSomeNS (some fetchFaultAcc.ss) = true := by decide +kernel
    exact Option.some.inj (eq_of_isSomeNS h)
  kind := by
    have fetch := congrArg Access.fetch fetchFaultAccess
    change (fetchFaultAcc.acctype == .AccessType_IFETCH) = true at fetch
    cases kind : fetchFaultAcc.acctype
    all_goals first
      | exact Or.inr (Or.inl rfl)
      | (rw [kind] at fetch; cases fetch)
  plain := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  s1on := by decide +kernel
  execEL0 := gb10_inScope.execEL0
  aarch64 := gb10_inScope.aarch64
  aa64el0 := gb10_inScope.aa64el0
  noA32 := gb10_inScope.noA32
  curSS := by
    have h := gb10_inScope.curSS
    have ns : fetchFaultAcc.ss = .SS_NonSecure := by
      have hs : isSomeNS (some fetchFaultAcc.ss) = true := by decide +kernel
      exact Option.some.inj (eq_of_isSomeNS hs)
    rw [ns]
    exact h
  noSPE := gb10_inScope.noSPE
  debugQuiet := gb10_inScope.debugQuiet
  descMem := by
    intro a ha i hi
    rw [fetchFaultReads] at ha
    exact gb10_inScope.descMem a (by rwa [scope_reads]) i hi

/-- The fetch fails at level zero because the descriptor at PA zero is invalid. -/
theorem gb10_fetchFault_outcomes :
    ∀ alt ∈ (translate scopeCfg (memOf scopeState) fetchAccess 0#64).alts,
      alt.outcome = .fault .translation 0 := by
  let faultAtZero : Alt → Bool := fun alt => match alt.outcome with
    | .fault .translation 0 => true
    | _ => false
  have allFault : (translate scopeCfg (memOf scopeState) fetchAccess 0#64).alts.all
      faultAtZero = true := by
    rw [memOf_scope]
    decide +kernel
  intro alt member
  have selected := List.all_eq_true.mp allFault alt member
  cases outcome : alt.outcome with
  | ok pa attrs ng gp => simp [faultAtZero, outcome] at selected
  | fault k l =>
    cases k <;> cases l <;>
      first | rfl | (simp only [faultAtZero, outcome] at selected; cases selected)

theorem gb10_fetchFaultScope : FetchScope scopeState where
  ready := ⟨gb10_inScope.execEL0, gb10_inScope.aarch64, rfl, rfl, rfl⟩
  softwareStepOff := rfl
  scope := ⟨fetchFaultAcc, scopeCfg, fetchFaultAcc_eq, gb10_fetchFault_inScope⟩

theorem gb10_fetch_translation_fault :
    Runs (AArch64_TranslateAddress 0#64 fetchFaultAcc true 4) scopeState
      (fun ad _ => Exception.TranslationFaultShape ad.fault ∧ ad.fault.access = fetchFaultAcc ∧
        ad.fault.statuscode = .Fault_Translation ∧ ad.fault.level = 0) := by
  refine (Exception.translateAddress_with_fault_shape gb10_fetchFault_inScope true 4).mono
    fun ad _ h => ?_
  obtain ⟨alt, member, _, agree, _, _, shape⟩ := h
  rw [fetchFaultAccess] at member
  rw [gb10_fetchFault_outcomes alt member] at agree
  simp only [Agrees, FaultKind.code] at agree
  have fault : IsFault ad = true := by rw [IsFault, agree.2.1]; rfl
  exact ⟨(shape fault).1, (shape fault).2, agree.2.1, agree.2.2.1⟩

/-- The zero-PTE GB10 fixture reaches the routed exception-entry handoff through the actual instruction fetch. -/
theorem gb10_fetch_abort_handoff :
    ∃ (ad : AddressDescriptor) (beforeAbort beforeEntry : State) (record : ExceptionRecord)
      (tail : Unit → SailM (__InstrEnc × BitVec 32)),
      Exception.TranslationFaultShape ad.fault ∧ ad.fault.access.acctype = .AccessType_IFETCH ∧
      Exception.Drive.Same beforeAbort beforeEntry ∧ beforeAbort.regs._PC = 0#64 ∧
      (__FetchInstr 0#64 : SailM (__InstrEnc × BitVec 32)) scopeState =
        ((take_exception (some ad.fault) >>= fun _ =>
          AArch64_TakeException (Exception.abortTarget (Regime.el2Enabled beforeAbort).1
            ((Register.HCR_EL2.get beforeAbort.regs).getLsbD 27) false) record 0#64 0) >>= tail)
          beforeEntry := by
  have context : Debug.UserCtx scopeState := Exception.userCtx_congr vheWitness_userCtx scope_regs
  have nv2 : featureAt scopeState.regs .FEAT_NV2 = false :=
    featureAt_of_commonFeature (matchesChip_of_full scopeShape.hardware.full) (by decide)
  exact fetch_abort_handoff scopeState gb10_fetchFaultScope scopeCfg scopeCfg_eq
    (fun alt member => ⟨.translation, 0, gb10_fetchFault_outcomes alt member⟩)
    context nv2

private theorem mappedFetch_missingByte : mappedState.mem[0x40000000]? = none := by
  rw [mapped_get]
  decide +kernel

private theorem mappedFetch_ok :
    okResult (translate mappedCfg (memOf mappedState) fetchAccess 0#64) = some (0x40000000, none) := by
  let correct : Option (Nat × Option LeafUpdate) → Bool
    | some (pa, none) => pa == 0x40000000
    | _ => false
  have h : correct (okResult (translate mappedCfg (memOf mappedState) fetchAccess 0#64)) = true := by
    rw [memOf_mapped]
    decide +kernel
  cases e : okResult (translate mappedCfg (memOf mappedState) fetchAccess 0#64) with
  | none => simp [e, correct] at h
  | some entry =>
    rcases entry with ⟨pa, update⟩
    cases update with
    | none =>
      simp [e, correct] at h
      rw [h]
    | some _ => simp [e, correct] at h

private theorem mappedFetch_payload_absent : fetchWord? mappedState 0#64 = none := by
  have byteAbsent : el0FetchByte? mappedState 0#64 = none := by
    unfold el0FetchByte?
    rw [mappedCfg_eq]
    change (okResult (translate mappedCfg (memOf mappedState) fetchAccess 0#64) >>= fun (pa, u) =>
      need (!isMMIO pa) >>= fun _ => (applyUpdate mappedCfg.ee mappedState.mem u)[pa]?) = none
    rw [mappedFetch_ok]
    change (need (!isMMIO 0x40000000) >>= fun _ =>
      (applyUpdate mappedCfg.ee mappedState.mem none)[0x40000000]?) = none
    change (need (!isMMIO 0x40000000) >>= fun _ => mappedState.mem[0x40000000]?) = none
    rw [mappedFetch_missingByte]
    cases need (!isMMIO 0x40000000) <;> rfl
  unfold fetchWord?
  rw [byteAbsent]
  rfl

/-- The mapped GB10 fixture translates IFETCH successfully, but the first
physical payload byte is missing and the fetch view returns no word. -/
theorem gb10_fetch_mapped_payload_absent :
    FetchScope mappedState ∧
      okResult (translate mappedCfg (memOf mappedState) fetchAccess mappedState.regs._PC) =
        some (0x40000000, none) ∧
      isMMIO 0x40000000 = false ∧ mappedState.mem[0x40000000]? = none ∧
      fetchWord? mappedState mappedState.regs._PC = none :=
  ⟨gb10_fetch_scope, mappedFetch_ok, by decide +kernel, mappedFetch_missingByte, mappedFetch_payload_absent⟩


end IsaWitness.Chip.GB10
