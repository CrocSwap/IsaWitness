/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SimdSingleOutcome
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.PstateWriteReady
public import IsaWitness.Chip.GB10.IndexedMemoryBodyOutcome
import all IsaWitness.Chip.GB10.IndexedMemoryBodyOutcome
public import IsaWitness.Chip.GB10.MsrImmediateRetryLiveness
import all IsaWitness.Std.Forms.System.ImmediateComplete
import all IsaWitness.Std.UserView.Decode.Forms.Internal.Retry
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SeeRetryProofs
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemControlNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Cycle.Internal.CycleSError
import all IsaWitness.Chip.GB10.MsrImmediateRetryLiveness
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.SimdAccess
open IsaWitness.Std.LdstKit IsaWitness.Std.Mem IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Forms.SimdFpUnsigned (transferSize)
open IsaWitness.Chip IsaWitness.Std.Exception
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 14000

open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.Kit.Core.ObservationFrame
open Forms.System.MsrImmediate
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
private theorem systemAccess24_ready (target : BitVec 2) (s : State)
    (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (level : target = EL1 ∨ target = EL2) (enabled : target = EL2 → el2At s.regs = true) :
    ∃ final, AArch64_SystemAccessTrap target 24 s = .error (.User (.Error_ExceptionTaken ())) final ∧
      CycleEpilogueReady final := by
  have user := ((cycleExecReady_iff _).1 phase).1.user
  have avail : haveEL s.regs target = true := by
    rcases level with h | h
    · rw [h]; rfl
    · rw [h, SimdAccess.haveEL2_eq _ user.noAArch32Above]
      have en := enabled h
      unfold el2At at en
      simp only [Bool.and_eq_true] at en
      exact en.1
  have upper : target ≠ EL0 := by rcases level with h | h <;> rw [h] <;> decide
  obtain ⟨_, before, ⟨record, kind, noPa, rfl⟩, same, routed⟩ :=
    systemTrap_handoff target s user.el0 upper avail
  obtain ⟨final, taken, done⟩ := gb10_routedEntry_outcome target record s before same phase encoding matched
    (level.imp_right Or.inl) (fun h => by rw [SimdAccess.el2EnabledSites s user.noAArch32Above user.aa64el0]; exact enabled h)
    (by simp [entryLivenessKind_iff, kind]) noPa
  exact ⟨final, routed.trans taken, done⟩

private theorem simpleWrite_ready (field : PSTATEField) (operand : BitVec 4) (s : State)
    (phase : CycleExecReady s)
    (allowed : field = .PSTATEField_SSBS ∨ field = .PSTATEField_DIT ∨
      field = .PSTATEField_TCO ∨ field = .PSTATEField_DAIFSet ∨ field = .PSTATEField_DAIFClr) :
    MemoryDecodeOutcome CycleExecReady ((writePState field operand).run s) := by
  rw [writePState_run]
  let bit (i : Nat) := BitVec.setWidth 1 (BitVec.join1 [BitVec.access operand i])
  let old := s.regs.PSTATE
  have put (p : ProcState) (mode : {p with EL := old.EL, nRW := old.nRW} = p)
      (done : execute_aarch64_instrs_system_register_cpsr field operand s =
        .ok () {s with regs := {s.regs with PSTATE := p}}) :
      MemoryDecodeOutcome CycleExecReady (execute_aarch64_instrs_system_register_cpsr field operand s) := by
    have l := cycleExecReady_pstate s p phase
    change CycleExecReady {s with regs := {s.regs with PSTATE := {p with EL := old.EL, nRW := old.nRW}}} at l
    rw [mode] at l
    exact .inl (.inl ⟨(), _, done, l⟩)
  rcases allowed with rfl | rfl | rfl | rfl | rfl
  · exact put {old with SSBS := bit 0} rfl rfl
  · exact put {old with DIT := bit 0} rfl rfl
  · exact put {old with TCO := bit 0} rfl rfl
  · exact put {old with D := old.D ||| bit 3, A := old.A ||| bit 2, I := old.I ||| bit 1, F := old.F ||| bit 0} rfl (by simp only [execute_aarch64_instrs_system_register_cpsr, Bind.bind, EStateM.bind, PreSail.readReg_apply, PreSail.writeReg_apply, Register.PSTATE, old, bit])
  · exact put {old with D := old.D &&& ~~~(bit 3), A := old.A &&& ~~~(bit 2), I := old.I &&& ~~~(bit 1), F := old.F &&& ~~~(bit 0)} rfl (by simp only [execute_aarch64_instrs_system_register_cpsr, Bind.bind, EStateM.bind, PreSail.readReg_apply, PreSail.writeReg_apply, Register.PSTATE, old, bit])

private theorem immediateRejected_ready (s : State) (valid : CycleExecReady s) :
    MemoryDecodeOutcome CycleExecReady (undefined.run s) := .inr ⟨s, rfl, valid⟩

private theorem immediateDAIF_ready (field : PSTATEField) (operand : BitVec 4) (s : State) (phase : CycleExecReady s)
    (allowed : field = .PSTATEField_DAIFSet ∨ field = .PSTATEField_DAIFClr)
    (trap : ∀ (target : BitVec 2) t, t.regs = s.regs → (target = EL1 ∨ target = EL2) →
      (target = EL2 → el2At t.regs = true) →
      ∃ final, AArch64_SystemAccessTrap target 24 t = .error (.User (.Error_ExceptionTaken ())) final ∧ CycleEpilogueReady final) :
    MemoryDecodeOutcome CycleExecReady ((daif field operand).run s) := by
  have simple (t : State) (same : t.regs = s.regs) : MemoryDecodeOutcome CycleExecReady ((writePState field operand).run t) :=
    simpleWrite_ready field operand t (Decode.cycleExecReady_sameRegs same phase) (Or.inr (Or.inr (Or.inr allowed)))
  have enter (target : BitVec 2) (t : State) (same : t.regs = s.regs)
      (level : target = EL1 ∨ target = EL2) (enabled : target = EL2 → el2At t.regs = true) :
      MemoryDecodeOutcome CycleExecReady ((trapThen target (writePState field operand)).run t) := by
    obtain ⟨final, taken, done⟩ := trap target t same level enabled
    refine .inl (.inr ⟨final, ?_, done⟩)
    simp only [trapThen, Prog.run_call, IsaWitness.Std.Call.run, Exc.run, taken]
  have trapRoute (t : State) (same : t.regs = s.regs) : MemoryDecodeOutcome CycleExecReady ((daifTrap field operand).run t) := by
    unfold daifTrap
    rw [askEL2_run]
    let u := BtiStep.bumpsState (el2Sites t.regs) t
    have regs : u.regs = t.regs := BtiStep.bumpsState_regs _ _
    have at1 : EL1 ≠ EL2 := by decide
    cases enabled : el2At t.regs
    · exact enter EL1 u (regs.trans same) (Or.inl rfl) (fun eq => False.elim (at1 eq))
    · simp only [↓reduceIte, testRegs, Prog.run_test]
      split
      · exact enter EL2 u (regs.trans same) (Or.inr rfl) (fun _ => regs ▸ enabled)
      · exact enter EL1 u (regs.trans same) (Or.inl rfl) (fun eq => False.elim (at1 eq))
  unfold daif
  rw [askHost_run]
  let t := BtiStep.bumpsState (hostSites s.regs) s
  have regs : t.regs = s.regs := BtiStep.bumpsState_regs _ _
  cases host : hostAt s.regs
  · simp only [Bool.false_eq_true, ↓reduceIte, testRegs, Prog.run_test]
    split
    · exact trapRoute t regs
    · exact simple t regs
  · exact trapRoute t regs

private theorem ordinarySelected_ready (op2 : BitVec 3) (crm : BitVec 4) (s : State) (phase : CycleExecReady s)
    (noSme : featureAt s.regs .FEAT_SME = false)
    (trap : ∀ (target : BitVec 2) t, t.regs = s.regs → (target = EL1 ∨ target = EL2) →
      (target = EL2 → el2At t.regs = true) →
      ∃ final, AArch64_SystemAccessTrap target 24 t = .error (.User (.Error_ExceptionTaken ())) final ∧ CycleEpilogueReady final) :
    MemoryDecodeOutcome CycleExecReady ((selected op2 crm).run s) := by
  rcases opCases op2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact immediateRejected_ready s phase
  · simp only [selected, featureGate, testRegs, Prog.run_test]
    split
    · exact simpleWrite_ready _ _ s phase (Or.inl rfl)
    · exact immediateRejected_ready s phase
  · simp only [selected, featureGate, testRegs, Prog.run_test]
    split
    · exact simpleWrite_ready _ _ s phase (Or.inr (Or.inl rfl))
    · exact immediateRejected_ready s phase
  · simp only [selected]
    split <;> try (split <;> try split)
    all_goals
      try simp only [featureGate, testRegs, Prog.run_test, noSme, Bool.false_eq_true, ↓reduceIte]
      exact immediateRejected_ready s phase
  · simp only [selected, featureGate, testRegs, Prog.run_test]
    split
    · exact simpleWrite_ready _ _ s phase (Or.inr (Or.inr (Or.inl rfl)))
    · exact immediateRejected_ready s phase
  · exact immediateRejected_ready s phase
  · exact immediateDAIF_ready _ _ s phase (Or.inl rfl) trap
  · exact immediateDAIF_ready _ _ s phase (Or.inr rfl) trap

private theorem ordinaryBody_ready (x : Fields) (s : State)
    (el0 : s.regs.PSTATE.EL = EL0) (no32 : noAArch32Above s.regs)
    (aa64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (noTme : featureAt s.regs .FEAT_TME = false) (noSme : featureAt s.regs .FEAT_SME = false)
    (phase : CycleExecReady s) (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    MemoryDecodeOutcome CycleExecReady (body x s) := by
  rw [complete_run x s el0 no32 aa64]
  have check : (accessCall x).run s = .ok () s := by
    change AArch64_CheckSystemAccess 0#2 x.op1 4#4 x.crm x.op2 31#5 0#1 s = .ok () s
    simp only [AArch64_CheckSystemAccess, HaveTME, feature_run, noTme,
      Bind.bind, EStateM.bind, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure]
  have executed : (complete x).run s = (continuation x.op1 x.op2 x.crm).run s := by
    simp only [complete, Prog.run_call, check]
  rw [executed]
  unfold continuation
  simp only [Prog.run_bump]
  split
  · simp only [Prog.run_bump]
    let u := bumpState 4663 (bumpState 4662 s)
    have regs : u.regs = s.regs := rfl
    exact ordinarySelected_ready _ _ u (Decode.cycleExecReady_sameRegs regs phase) (regs.symm ▸ noSme)
      (fun target t same level enabled => systemAccess24_ready target t (Decode.cycleExecReady_sameRegs (same.trans regs) phase) ((same.trans regs).symm ▸ enc) ((same.trans regs).symm ▸ matched) level enabled)
  · exact immediateRejected_ready _ (Decode.cycleExecReady_sameRegs (by rfl) phase)

private theorem afterEod_ready (rest : SailM Unit) (s : State) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) (ordinary : MemoryDecodeOutcome CycleExecReady (rest s)) :
    MemoryDecodeOutcome CycleExecReady (EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => rest) s) := by
  have step := ((cycleExecReady_iff s).1 phase).1
  rcases gb10_systemEndOfDecode_outcomes s step.user (haltedAt_of_off step.off)
      (catchQuiet_of_off s s step.off (same_refl' s)) encoding matched with ok | ⟨t, taken⟩
  · simpa only [EStateM.bind, ok] using ordinary
  · have ep := gb10_systemEndOfDecode_ready (Extra := fun _ => True) s phase True.intro encoding matched
    rw [taken] at ep
    exact .inl (.inr ⟨t, by simp only [EStateM.bind, taken], ep⟩)

private theorem xaflag_ready (s : State) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    MemoryDecodeOutcome CycleExecReady (decode_xaflag_aarch64_instrs_integer_flags_xaflag 0#4 s) := by
  unfold decode_xaflag_aarch64_instrs_integer_flags_xaflag
  simp only [HaveFlagFormatExt, feature_run, bind, EStateM.bind]
  cases h : featureAt s.regs .FEAT_FlagM2
  · simpa only [h, Bool.not_false, ↓reduceIte, EStateM.bind] using
      afterEod_ready (sailThrow (.Error_Undefined ())) s phase encoding matched (.inr ⟨s, rfl, phase⟩)
  · let old := s.regs.PSTATE
    let ps := {old with N := ~~~old.C &&& ~~~old.Z, Z := old.Z &&& old.C, C := old.C ||| old.Z, V := ~~~old.C &&& old.Z}
    have normal : MemoryDecodeOutcome CycleExecReady (execute_aarch64_instrs_integer_flags_xaflag () s) :=
      .inl (.inl ⟨(), {s with regs := {s.regs with PSTATE := ps}}, (by simp only [execute_aarch64_instrs_integer_flags_xaflag, Bind.bind, EStateM.bind, PreSail.readReg_apply, PreSail.writeReg_apply, Register.PSTATE, ps, old]), cycleExecReady_pstate s ps phase⟩)
    simpa only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, EStateM.bind] using
      afterEod_ready (execute_aarch64_instrs_integer_flags_xaflag ()) s phase encoding matched normal

private theorem msrImmediateRetry_ready {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) {alias : String} (selected : routingError x = some alias) :
    MemoryDecodeOutcome CycleExecReady ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  let retry : State := {s with regs := Register.SEE.set form.seeIndex s.regs}
  have off := ((cycleExecReady_iff s).1 phase).1.off
  have retryReady : CycleExecReady retry := cycleExecReady_see s form.seeIndex phase
  have dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s =
      .error (.User (.Error_See alias)) retry := by
    rw [decode_eq real x _ s ready]
    simp only [routedBody, selected]
    rfl
  have running : haltedAt retry.regs = false := (show haltedAt s.regs = false from haltedAt_of_off off)
  have see : Register.SEE.get retry.regs = 703 := rfl
  rw [decodeExecute_eq_of_see (encode x) s retry off alias dispatch, executeA64_whenNotHalted _ _ running]
  have selector : x.op1 = 0#3 ∧ (x.op2 = 0#3 ∨ x.op2 = 1#3 ∨ x.op2 = 2#3) := by
    unfold routingError at selected
    split at selected
    · rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact ⟨h.1, Or.inl h.2⟩
    · split at selected
      · rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact ⟨h.1, Or.inr (Or.inl h.2)⟩
      · split at selected
        · rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact ⟨h.1, Or.inr (Or.inr h.2)⟩
        · cases selected
  rcases x with ⟨⟨op1, crm, op2⟩, _, _⟩
  obtain ⟨rfl, hop2⟩ := selector
  by_cases xaf : op2 = 1#3 ∧ crm = 0#4
  · rcases xaf with ⟨rfl, rfl⟩
    rw [encode, retry_msr_xaflag _ retry see]
    let after : State := {retry with regs := Register.SEE.set 1030 retry.regs}
    exact xaflag_ready after (cycleExecReady_see retry 1030 retryReady)
      (thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)) matched
  · rw [encode, retry_msr_unalloc _ retry op2 crm hop2 xaf see]
    exact afterEod_ready (sailThrow (.Error_Undefined ())) retry retryReady
      (thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)) matched
      (.inr ⟨retry, rfl, retryReady⟩)

theorem gb10_msrImmediate_selected {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady CycleExecReady CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  cases route : routingError x with
  | some alias =>
    have h := msrImmediateRetry_ready (real := real) x s ready phase encoding matched route
    have checked := h.checked
    exact ⟨checked.1, checked.2.2⟩
  | none =>
    let after := loadDecodeState form [] s
    have live : CycleExecReady after := cycleExecReady_see s form.seeIndex phase
    have user := ((cycleExecReady_iff after).1 live).1.user
    have chip : MatchesChipFull gb10 after.regs := matched
    apply simdReleaseBti_outcome_at (body := body) (sites := []) x s ready phase encoding matched
    · rw [decode_eq real x _ s ready]
      simp only [routedBody, route]
      rfl
    · apply MemoryDecodeOutcome.checked
      exact ordinaryBody_ready x after user.el0 user.noAArch32Above user.aa64el0 (gb10_no_tme chip)
        (featureAt_of_commonFeature (matchesChip_of_full chip) (by decide)) live
        (thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)) chip

end IsaWitness.Chip.GB10
end
