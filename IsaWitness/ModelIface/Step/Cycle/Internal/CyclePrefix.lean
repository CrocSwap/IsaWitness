/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Fetch.Internal.CycleAddress
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleBttCuts
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Config
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Step.CyclePrefixDefs
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.WKeep.InstTactic

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! The pre-fetch prefix sets EDSCR.PipeAdv. The write keeps the debug fields used by
readiness and fetch translation, and writing back the MDCCSR overlay leaves it unchanged. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Std.Exception.Drive (Same Keeps)
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep
open IsaWitness.Std.Kit.BitFieldSummary

set_option autoImplicit false
open IsaWitness.Std.UserView.StepInt
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

namespace IsaWitness.Std.UserView.CyclePrefix

private theorem updateSameSlice {w : Nat} (x : BitVec w) (start len : Nat) :
    Sail.BitVec.updateSubrange' x start len (BitVec.slice x start len) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases before : i < start
  · exact getLsbD_update_below _ _ _ _ before
  · by_cases after : start + len ≤ i
    · exact getLsbD_update_above _ _ _ _ after
    · have lower : start ≤ i := by omega
      have inside : i - start < len := by omega
      have back : start + (i - start) = i := by omega
      simp [Sail.BitVec.updateSubrange', BitVec.slice, hi, inside, back]
      cases x[i] <;> simp

private theorem pipeHaltFields (word : BitVec 32) :
    let updated := _update_EDSCR_Type_PipeAdv word 1#1
    _get_EDSCR_Type_HDE updated = _get_EDSCR_Type_HDE word ∧
    _get_EDSCR_Type_TDA updated = _get_EDSCR_Type_TDA word ∧
    _get_EDSCR_Type_STATUS updated = _get_EDSCR_Type_STATUS word := by
  simp (config := {decide := true}) [_update_EDSCR_Type_PipeAdv, _get_EDSCR_Type_HDE,
    _get_EDSCR_Type_TDA, _get_EDSCR_Type_STATUS, extract_update_below]

private theorem pipeChannel (r : Regs) :
    BitVec.slice (_update_EDSCR_Type_PipeAdv (Exception.edscrB r) 1#1) 29 2 =
      BitVec.slice (Register.MDCCSR_EL0.get r) 29 2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have few : i = 0 ∨ i = 1 := by omega
  rcases few with rfl | rfl <;>
    simp [BitVec.slice, _update_EDSCR_Type_PipeAdv, Exception.edscrB,
      Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange']

private theorem pipeWrite_run (s : State) :
    EDSCR_write (_update_EDSCR_Type_PipeAdv (Exception.edscrB s.regs) 1#1) s =
      .ok () (W pipeRegister () s) := by
  have same := updateSameSlice (Register.MDCCSR_EL0.get s.regs) 29 2
  change Sail.BitVec.updateSubrange (Register.MDCCSR_EL0.get s.regs) 30 29
      (BitVec.slice (Register.MDCCSR_EL0.get s.regs) 29 2) =
      Register.MDCCSR_EL0.get s.regs at same
  have setSelf : Register.MDCCSR_EL0.set (Register.MDCCSR_EL0.get s.regs) s.regs = s.regs := by
    simp [Register.MDCCSR_EL0, Regs.ref_BitVec_64, UserView.LocAlg.regmap_set_self]
  unfold EDSCR_write
  simp only [bind, EStateM.bind, PreSail.readReg_apply, PreSail.writeReg_apply, pipeChannel, same,
    setSelf]
  rfl

private theorem pipeViewFields (s : State) :
    let updated := Exception.edscrB (W pipeRegister () s).regs
    _get_EDSCR_Type_HDE updated = _get_EDSCR_Type_HDE (Exception.edscrB s.regs) ∧
    _get_EDSCR_Type_TDA updated = _get_EDSCR_Type_TDA (Exception.edscrB s.regs) ∧
    _get_EDSCR_Type_STATUS updated = _get_EDSCR_Type_STATUS (Exception.edscrB s.regs) := by
  let raw := _update_EDSCR_Type_PipeAdv (Exception.edscrB s.regs) 1#1
  have overlay := Debug.edscrHaltFields raw (BitVec.slice (Register.MDCCSR_EL0.get s.regs) 29 2)
  have pipe := pipeHaltFields (Exception.edscrB s.regs)
  exact ⟨overlay.1.trans pipe.1, overlay.2.1.trans pipe.2.1, overlay.2.2.trans pipe.2.2⟩

write_keep PipeKeep : pipeRegister

theorem _root_.IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.Halted (u : Unit) :
  PipeKeep (Halted u) := by
  cases u
  refine (PipeKeep.iff _).2 (WKeep.of_eq _ _ fun _ s => ?_)
  rw [Exception.halted_run, Exception.halted_run]
  simp only [Exception.haltedB, pipeViewFields s |>.2.2, mapFin]

#prop_gen ArmFull.Functions.StatisticalProfilingEnabled PipeKeep
  IsaWitness.Std.UserView.CyclePrefix.PipeAuto by
  write_keep_inst_tac PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.BranchRecordAllowed PipeKeep
  IsaWitness.Std.UserView.CyclePrefix.PipeAuto by
  write_keep_inst_tac PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.EDECCR_read PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto by
  write_keep_inst_tac PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.TranslationRegime PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
  by
  write_keep_inst_tac PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.AArch64_S1Enabled PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
  by
  write_keep_inst_tac PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.EL2Enabled PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto by
  write_keep_inst_tac PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.HaveRME PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto by
  write_keep_inst_tac PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.AArch64_GetS1TTWParams PipeKeep
  IsaWitness.Std.UserView.CyclePrefix.PipeAuto by
  write_keep_inst_tac PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.AArch64_HaveS1TG PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
  by
  write_keep_inst_tac PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.AArch64_S1E0POEnabled PipeKeep
  IsaWitness.Std.UserView.CyclePrefix.PipeAuto by
  write_keep_inst_tac PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.AArch64_S1MinTxSZ PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
  by
  write_keep_inst_tac PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.AArch64_MaxTxSZ PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto by
  write_keep_inst_tac PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.S1ConstrainUnpredictableRESMAIR PipeKeep
  IsaWitness.Std.UserView.CyclePrefix.PipeAuto by
  write_keep_inst_tac PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.AArch64_S1EPD PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto by
  write_keep_inst_tac PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.AArch64_S1TTBR PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto by
  write_keep_inst_tac PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.Have52BitPAExt PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto by
  write_keep_inst_tac PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.AArch64_PAMax PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto by
  write_keep_inst_tac PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.AArch64_PhysicalAddressSize PipeKeep
  IsaWitness.Std.UserView.CyclePrefix.PipeAuto by
  write_keep_inst_tac PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.AArch64_S1DCacheEnabled PipeKeep
  IsaWitness.Std.UserView.CyclePrefix.PipeAuto by
  write_keep_inst_tac PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.AArch64_S1ICacheEnabled PipeKeep
  IsaWitness.Std.UserView.CyclePrefix.PipeAuto by
  write_keep_inst_tac PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.__IMPDEF_boolean PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
  by
  write_keep_inst_tac PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.AArch64_BlocknTFaults PipeKeep
  IsaWitness.Std.UserView.CyclePrefix.PipeAuto by
  write_keep_inst_tac PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.CurrentSecurityState PipeKeep
  IsaWitness.Std.UserView.CyclePrefix.PipeAuto by
  write_keep_inst_tac PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto

#prop_gen ArmFull.Functions.CreateAccDescIFetch PipeKeep
  IsaWitness.Std.UserView.CyclePrefix.PipeAuto by
  write_keep_inst_tac PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
-- Skip EDSCR_read in these dependency lists. Its full return value changes; Halted only reads
-- STATUS.
#prop_gen_slice ArmFull.Functions.DoubleLockStatus PipeKeep
  IsaWitness.Std.UserView.CyclePrefix.PipeAuto 0 5 by
  write_keep_inst_tac PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen_slice ArmFull.Functions.DoubleLockStatus PipeKeep
  IsaWitness.Std.UserView.CyclePrefix.PipeAuto 6 44 by
  write_keep_inst_tac PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen_slice ArmFull.Functions.HaltingAllowed PipeKeep
  IsaWitness.Std.UserView.CyclePrefix.PipeAuto 0 56 by
  write_keep_inst_tac PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen_slice ArmFull.Functions.HaltingAllowed PipeKeep
  IsaWitness.Std.UserView.CyclePrefix.PipeAuto 57 63 by
  write_keep_inst_tac PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen_slice ArmFull.Functions.AArch64_GenerateDebugExceptionsFrom PipeKeep
  IsaWitness.Std.UserView.CyclePrefix.PipeAuto 0 45 by
  write_keep_inst_tac PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen_slice ArmFull.Functions.AArch64_GenerateDebugExceptionsFrom PipeKeep
  IsaWitness.Std.UserView.CyclePrefix.PipeAuto 46 53 by
  write_keep_inst_tac PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen_slice ArmFull.Functions.AArch64_GenerateDebugExceptions PipeKeep
  IsaWitness.Std.UserView.CyclePrefix.PipeAuto 0 45 by
  write_keep_inst_tac PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen_slice ArmFull.Functions.AArch64_GenerateDebugExceptions PipeKeep
  IsaWitness.Std.UserView.CyclePrefix.PipeAuto 46 65 by
  write_keep_inst_tac PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto

theorem
  _root_.IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaltOnBreakpointOrWatchpoint
    (u : Unit) :
    PipeKeep (HaltOnBreakpointOrWatchpoint u) := by
  cases u
  refine (PipeKeep.iff _).2 (WKeep.of_eq _ _ fun _ s => ?_)
  have allowed := (wKeep_iff pipeRegister _).1 ((PipeKeep.iff _).1
    (PipeAuto.ArmFull.Functions.HaltingAllowed ())) () s
  unfold _root_.ArmFull.Functions.HaltOnBreakpointOrWatchpoint
  simp only [bind, EStateM.bind, allowed]
  cases found : HaltingAllowed () s with
  | error e t => rfl
  | ok allowed t =>
    cases allowed <;>
      simp only [EStateM.bind, mapFin, Bool.false_eq_true, ite_false, ite_true,
        Exception.edscr_read_run,
        (pipeViewFields t).1, pure, EStateM.pure]
    all_goals split <;> rfl

private theorem cfgAt_Pipe (s : State) (va : BitVec 64) :
    cfgAt (W pipeRegister () s) va = cfgAt s va := by
  unfold cfgAt
  simp only [CycleAddress.runVal_write ((PipeKeep.iff _).1
    (PipeAuto.ArmFull.Functions.TranslationRegime _)),
    CycleAddress.runVal_write ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.AArch64_S1Enabled _
      _)),
    CycleAddress.runVal_write ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.EL2Enabled _)),
    CycleAddress.runVal_write ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.HaveRME _)),
    CycleAddress.runVal_write ((PipeKeep.iff _).1
      (PipeAuto.ArmFull.Functions.AArch64_GetS1TTWParams _ _ _)),
    CycleAddress.runVal_write ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.AArch64_HaveS1TG _)),
    CycleAddress.runVal_write ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.AArch64_S1E0POEnabled
      _ _)),
    CycleAddress.runVal_write ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.AArch64_S1MinTxSZ _ _
      _ _)),
    CycleAddress.runVal_write ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.AArch64_MaxTxSZ _)),
    CycleAddress.runVal_write ((PipeKeep.iff _).1
      (PipeAuto.ArmFull.Functions.S1ConstrainUnpredictableRESMAIR _ _)),
    CycleAddress.runVal_write ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.AArch64_S1EPD _ _)),
    CycleAddress.runVal_write ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.AArch64_S1TTBR _ _)),
    CycleAddress.runVal_write ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.Have52BitPAExt _)),
    CycleAddress.runVal_write ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.AArch64_PAMax _)),
    CycleAddress.runVal_write ((PipeKeep.iff _).1
      (PipeAuto.ArmFull.Functions.AArch64_PhysicalAddressSize _ _ _)),
    CycleAddress.runVal_write ((PipeKeep.iff _).1
      (PipeAuto.ArmFull.Functions.AArch64_S1DCacheEnabled _)),
    CycleAddress.runVal_write ((PipeKeep.iff _).1
      (PipeAuto.ArmFull.Functions.AArch64_S1ICacheEnabled _)),
    CycleAddress.runVal_write ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.__IMPDEF_boolean _)),
    CycleAddress.runVal_write ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.AArch64_BlocknTFaults
      _ _)),
    show Register.__tlb_enabled.get (W pipeRegister () s).regs = Register.__tlb_enabled.get s.regs
      from rfl,
    show Register.TCR_EL1.get (W pipeRegister () s).regs = Register.TCR_EL1.get s.regs from rfl,
    show Register.TCR_EL2.get (W pipeRegister () s).regs = Register.TCR_EL2.get s.regs from rfl]

private theorem fetchScope_Pipe (s : State) (h : FetchScope s) :
    FetchScope (W pipeRegister () s) := by
  obtain ⟨acc, c, hacc, hs⟩ := h.scope
  refine ⟨⟨h.ready.el0, h.ready.aarch64, h.ready.legal, h.ready.aligned, h.ready.noStep⟩,
    h.softwareStepOff, ⟨acc, c, ?_, ?_⟩⟩
  · simpa only [ifetchAcc, CycleAddress.runVal_write
      ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.CreateAccDescIFetch _))] using hacc
  · refine {
      cfg := ?_
      el0 := hs.el0
      nonsecure := hs.nonsecure
      kind := hs.kind
      plain := hs.plain
      s1on := ?_
      execEL0 := hs.execEL0
      aarch64 := hs.aarch64
      aa64el0 := hs.aa64el0
      noA32 := hs.noA32
      curSS := ?_
      noSPE := hs.noSPE
      debugQuiet := ?_
      descMem := hs.descMem }
    · simpa only [cfgAt_Pipe,
        show (W pipeRegister () s).regs._PC = s.regs._PC from rfl] using hs.cfg
    · simpa only [CycleAddress.runVal_write
        ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.AArch64_S1Enabled _ _))] using hs.s1on
    · simpa only [CycleAddress.runVal_write
        ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.CurrentSecurityState _))] using hs.curSS
    · simpa only [CycleAddress.runVal_write
        ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.AArch64_GenerateDebugExceptions _)),
        CycleAddress.runVal_write
        ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.HaltOnBreakpointOrWatchpoint _)),
        show Register.MDSCR_EL1.get (W pipeRegister () s).regs = Register.MDSCR_EL1.get s.regs
          from rfl] using hs.debugQuiet

private theorem stepReady_Pipe (s : State) (h : StepReady s) :
    StepReady (W pipeRegister () s) := by
  let t := W pipeRegister () s
  obtain ⟨word, edscr, hde, tda, status⟩ := h.off.noHalt.edscr
  have old := Exception.edscr_read_run s
  obtain ⟨u, result, _⟩ := edscr s ⟨rfl, rfl, rfl, rfl⟩
  rw [old] at result
  have asWord := (EStateM.Result.ok.inj result).1
  have fields := pipeViewFields s
  refine ⟨⟨h.off.mdscr, ⟨⟨Exception.edscrB t.regs, Debug.edscr_answers t, ?_, ?_, ?_⟩,
      ?_, h.off.noHalt.edecr⟩, ?_, h.off.speIdle, ?_⟩,
    ⟨h.user.el0, h.user.aarch64, h.user.noAArch32Above, h.user.securityEncoding,
      h.user.aa64el0, h.user.pmuCounters⟩,
    ⟨h.cycle.emulatorOff, h.cycle.edesrZero⟩, h.btt⟩
  · exact fields.1.trans (asWord ▸ hde)
  · exact fields.2.1.trans (asWord ▸ tda)
  · simpa only [show Exception.edscrB t.regs = Exception.edscrB (W pipeRegister () s).regs from rfl,
      fields.2.2, asWord] using status
  · exact CycleAddress.answers_write ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.EDECCR_read
      _)) s () h.off.noHalt.edeccr
  · exact CycleAddress.answers_write ((PipeKeep.iff _).1
      (PipeAuto.ArmFull.Functions.StatisticalProfilingEnabled _))
      s () h.off.speOff
  · exact CycleAddress.answers_write ((PipeKeep.iff _).1
      (PipeAuto.ArmFull.Functions.BranchRecordAllowed _))
      s () h.off.brbeOff

private theorem userPrefix_state {s t : State} {v : __InstrEnc × BitVec 32}
    (hz : EdesrZero s.regs) (result : userPrefix s = .ok v t) : t = W pipeRegister () s := by
  rw [userPrefix_eq_core s hz, userPrefixCore_before_debug] at result
  simp only [userPrefixA, bind, EStateM.bind, undefined___InstrEnc, internal_pick_at,
    PreSail.internal_pick_at, PreSail.chooseAt, PreSail.undefined_bitvector_at,
    get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, Exception.edscr_read_run,
    pipeWrite_run, PreSail.readReg_apply, EStateM.Result.ok.injEq] at result
  exact result.2.symm

/-- Under the cycle readiness conditions, the complete prefix keeps readiness for fetch. -/
theorem userPrefix_ready {s t : State} {v : __InstrEnc × BitVec 32}
    (ready : StepReady s) (scope : FetchScope s) (result : userPrefix s = .ok v t) :
    StepReady t ∧ FetchScope t :=
  (userPrefix_state ready.cycle.edesrZero result).symm ▸ ⟨stepReady_Pipe s ready, fetchScope_Pipe s
    scope⟩


end IsaWitness.Std.UserView.CyclePrefix
end
