/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3Parts
public import IsaWitness.Std.Cycle.Proof.S3Fetch
public import IsaWitness.Std.Cycle.Proof.S3PartsSat
public import IsaWitness.Std.Forms.System.DebugChangeForms
public import IsaWitness.Std.Forms.System.HaltControl
public import IsaWitness.Std.Forms.System.DsbBody
public import IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
import all IsaWitness.Std.Forms.System.HaltControl
import all IsaWitness.Std.Forms.System.DsbBody
import all IsaWitness.Std.Forms.System.DebugChangeForms
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
import all IsaWitness.Std.Cycle.Proof.PilotAddImm
import all IsaWitness.Std.Model.Run
public import IsaWitness.Std.Cycle.Proof.S3DebugTxUnreachable.Defs
import all IsaWitness.Std.Cycle.Proof.S3DebugTxUnreachable.Defs

/-!
# S3 debug and transaction calls unreachable (`CallKind.debug` / `CallKind.failDsbTransaction`)

Closes S3-OPEN-OBLIGATIONS rows 9–12 (`debug` in DCPS1-3 and HLT, `failDsbTransaction` in DSB) with zero new S3
hypotheses, from the execute-ready state `sX` of the signed parts:

* DCPS: `DebugChange.body` tests `haltedAt` first. `StepReady sX` (part of `CycleExecReady sX`) gives `Debug.Off.noHalt.edscr`, EDSCR.STATUS
  ∈ {1, 2}, so `haltedAt sX.regs = false` and the body runs its UNDEFINED branch.
* HLT: `HaltControl.prog` needs `allowed = hde && haltingAllowed`. The same `noHalt.edscr` gives EDSCR.HDE = 0, so
  `hde = false`, the skip list is empty and the program runs its UNDEFINED branch.
* DSB: `DsbBody.prog .DSBAlias_DSB` calls `failDsbTransaction` only under `inTransaction = FEAT_TME ∧ TSTATE.depth > 0`.
  `UserReadyCycle.noTx` (signed) holds at the fetch state (`s4_chain`); `fetchRegs` and `userMid` keep `FeatureImpl` and
  `TSTATE` (`userMid_keeps_tx`), so `inTransaction sX.regs = false`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms IsaWitness.Std.Forms.System IsaWitness.Std.UserView
open IsaWitness.Std.UserView.CycleExecuteFrames IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-! ## EDSCR at an execute-ready state -/

/-- Not-halting configuration pins EDSCR: HDE = 0, and STATUS is a non-debug value. -/
theorem edscr_of_noHalt {s : State} (h : Debug.NoHaltConfig s) :
    _get_EDSCR_Type_HDE (Exception.edscrB s.regs) = 0#1 ∧
      (_get_EDSCR_Type_STATUS (Exception.edscrB s.regs) = 1#6 ∨
        _get_EDSCR_Type_STATUS (Exception.edscrB s.regs) = 2#6) := by
  obtain ⟨w, ans, hde, -, st⟩ := h.edscr
  obtain ⟨u, before, _⟩ := ans s ⟨rfl, rfl, rfl, rfl⟩
  rw [Exception.edscr_read_run] at before
  have e := (EStateM.Result.ok.inj before).1
  subst e
  exact ⟨hde, st⟩

/-- At a step-ready state (in particular an execute-ready one) the PE is not in Debug state. -/
theorem haltedAt_false_of_stepReady {s : State} (h : StepReady s) : haltedAt s.regs = false := by
  have st := (edscr_of_noHalt h.off.noHalt).2
  have eq : haltedAt s.regs = !(_get_EDSCR_Type_STATUS (Exception.edscrB s.regs) == 0b000001#6 ||
      _get_EDSCR_Type_STATUS (Exception.edscrB s.regs) == 0b000010#6) := rfl
  rw [eq]
  rcases st with st | st <;> rw [st] <;> decide

/-- At a step-ready state halting is disabled (EDSCR.HDE = 0). -/
theorem hde_false_of_stepReady {s : State} (h : StepReady s) : HaltControl.hde s.regs = false := by
  have hde := (edscr_of_noHalt h.off.noHalt).1
  have eq : HaltControl.hde s.regs = (_get_EDSCR_Type_HDE (Exception.edscrB s.regs) != 0#1) := rfl
  rw [eq, hde]
  decide

/-! ## Rows 9–10: DCPS and HLT -/

/-- DCPS1-3 at a step-ready state run their UNDEFINED branch: the `debug` call is unreachable. -/
theorem dcps_body_run_of_stepReady {s : State} (h : StepReady s) (target : BitVec 2) (bti : Bool) :
    (DebugChange.body target bti).run s = (EodCases.eodW bti DebugChange.undefinedExit).run s := by
  simp only [DebugChange.body, Prog.run_test, haltedAt_false_of_stepReady h, Bool.false_eq_true, ↓reduceIte]

/-- HLT at a step-ready state runs its UNDEFINED branch: the `debug` call is unreachable. -/
theorem hlt_prog_run_of_stepReady {s : State} (h : StepReady s) (bti : Bool) :
    (HaltControl.prog bti).run s = (EodCases.eodW bti HaltControl.undefinedExit).run s := by
  have hde := hde_false_of_stepReady h
  have sites : HaltControl.sites s.regs = [] := by
    simp only [HaltControl.sites, hde, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have allowed : HaltControl.allowed s.regs = false := by
    simp only [HaltControl.allowed, hde, Bool.false_and]
  simp only [HaltControl.prog, Prog.run_skip, sites, skipState, List.foldl, Prog.run_test, allowed,
    Bool.false_eq_true, ↓reduceIte]

/-! ## Rows 11–12: DSB transaction failure -/

theorem noTx_iff {r : Regs} : NoTx r ↔ featureAt r .FEAT_TME = false ∨ r.TSTATE.depth = 0 := Iff.rfl

theorem inTransaction_false {r : Regs} (h : NoTx r) : DsbBody.inTransaction r = false := by
  unfold DsbBody.inTransaction
  rcases noTx_iff.1 h with h | h
  · simp only [h, Bool.false_and]
  · simp only [h, Bool.and_eq_false_imp]
    intro _
    decide

/-- `NoTx` depends only on `FeatureImpl` and `TSTATE`. -/
theorem noTx_congr {r r' : Regs} (hf : r'.FeatureImpl = r.FeatureImpl) (ht : r'.TSTATE = r.TSTATE)
    (h : NoTx r) : NoTx r' := by
  unfold NoTx featureAt at *
  rw [hf, ht]
  exact h

/-- `userMid` keeps `FeatureImpl` and `TSTATE`: the PMU and SPE pre-execution steps write only `CycleAmbient`
(`Debug.Off.pmu_quiet`, `Debug.Off.spePre_quiet`), and the bookkeeping writes name other registers. -/
theorem userMid_keeps_tx (s : State) (enc : __InstrEnc) (opcode : BitVec 32) (h : StepReady s) :
    ∃ t, userMid enc opcode s = .ok () t ∧ t.regs.FeatureImpl = s.regs.FeatureImpl ∧
      t.regs.TSTATE = s.regs.TSTATE := by
  have emulator : __CheckForEmulatorTermination enc opcode s = .ok () s := by
    have off : (readReg Register.__emulator_termination_opcode : SailM (Option (BitVec 32))) s =
        .ok none s := by
      change EStateM.Result.ok (Register.__emulator_termination_opcode.get s.regs) s = _
      rw [show Register.__emulator_termination_opcode.get s.regs = none from h.cycle.emulatorOff]
    simp only [__CheckForEmulatorTermination, bind, EStateM.bind, off, pure, EStateM.pure]
  obtain ⟨a, pmu, mem, tags, events, _, regsA⟩ := Debug.Off.pmu_quiet s h.off h.user PMU_EVENT_INST_SPEC
  have debugA := success_projection readinessDebug _ (pmu_readinessDebug PMU_EVENT_INST_SPEC) s a () pmu
  have ha : StepReady a := stepReady_of_quiet h mem tags events regsA debugA
  have eqA := restore_cycleAmbient_eq regsA
  obtain ⟨cond, b, condition, hb, regsB⟩ := defaultCond_ready (midFlags a) enc (midFlags_ready a ha)
  have hr := recordInstr_ready b enc opcode cond hb
  obtain ⟨t, spe, mem', tags', events', _, regsT⟩ := Debug.Off.spePre_quiet (recordInstr b enc opcode cond) hr.off
  have eqT := restore_cycleAmbient_eq regsT
  refine ⟨t, ?_, ?_, ?_⟩
  · unfold userMid
    simp only [bind, EStateM.bind, emulator, pmu]
    change (((__DefaultCond enc) >>= fun c =>
      __SetThisInstrDetails enc opcode c >>= fun _ => SPEPreExecution ()) (midFlags a)) = _
    simp only [bind, EStateM.bind, condition]
    have details : __SetThisInstrDetails enc opcode cond b = .ok () (recordInstr b enc opcode cond) := rfl
    rw [details]
    exact spe
  · rw [eqT.2.2.1]
    change b.regs.FeatureImpl = _
    rw [regsB]
    exact eqA.2.2.1
  · rw [eqT.2.2.2.1]
    change b.regs.TSTATE = _
    rw [regsB]
    exact eqA.2.2.2.1

/-- At the execute state of a reached cycle there is no open transaction, and the state is step-ready. -/
theorem noTx_of_reachExec (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor)
    (hbase : S3HypBase inv s c acc) (sF sX : State) (drawn : __InstrEnc × BitVec 32) (w : BitVec 32)
    (hreach : ReachExec s sF sX drawn w) : NoTx sX.regs ∧ StepReady sX := by
  obtain ⟨s4, hfetch, hF, hmid⟩ := (reachExec_iff s sF sX drawn w).1 hreach
  have chain := s4_chain inv s c acc hbase hbase.hnoReset s4 drawn hfetch
  obtain ⟨_, -, hregs, hstep, -⟩ := fetchInstr_ok_facts inv s c acc hbase hbase.hnoReset hbase.noResidual
    hbase.hnoIllegal hbase.syncCfg hbase.nonSecure s4 drawn hfetch _ sF hF
  have hF4 : NoTx sF.regs := by
    refine noTx_congr (r := s4.regs) ?_ ?_ chain.1.noTx <;> rw [hregs] <;> rfl
  obtain ⟨t, ht, hfi, hts⟩ := userMid_keeps_tx sF .__A64 w hstep
  obtain ⟨t', ht', hready⟩ := userMid_ready sF .__A64 w hstep
  have e : t = sX := (EStateM.Result.ok.inj (ht.symm.trans hmid)).2
  have e' : t' = sX := (EStateM.Result.ok.inj (ht'.symm.trans hmid)).2
  subst e e'
  exact ⟨noTx_congr hfi hts hF4, hready⟩

/-- DSB at the execute state of a reached cycle never takes the `failDsbTransaction` branch. -/
theorem dsb_prog_run_of_noTx {s : State} (h : NoTx s.regs) (domain : MBReqDomain) (nxs : Bool)
    (types : MBReqTypes) :
    (DsbBody.prog .DSBAlias_DSB domain nxs types).run s =
      (if nxs then DsbBody.barrier domain types (fun _ => true)
       else .skip DsbBody.extraSites (DsbBody.barrier domain types (fun s => DsbBody.effectiveNxs s.regs))).run s := by
  simp only [DsbBody.prog, Prog.run_test, inTransaction_false h, Bool.false_eq_true, ↓reduceIte]

/-! ## Non-vacuity and negative controls -/

/-- **Non-vacuity.** At a concrete reached execute state (the ADD pilot) all three exclusions hold together. -/
theorem s3_debugTx_sat :
    ∃ inv s c acc sF sX drawn w, S3HypBase inv s c acc ∧ ReachExec s sF sX drawn w ∧
      haltedAt sX.regs = false ∧ HaltControl.hde sX.regs = false ∧ DsbBody.inTransaction sX.regs = false := by
  obtain ⟨inv, s, c, acc, sF, sX, drawn, w, _, hb, hr, _⟩ := s3_reachExec_sat
  obtain ⟨tx, ready⟩ := noTx_of_reachExec inv s c acc hb sF sX drawn w hr
  exact ⟨inv, s, c, acc, sF, sX, drawn, w, hb, hr, haltedAt_false_of_stepReady ready,
    hde_false_of_stepReady ready, inTransaction_false tx⟩

/-- **Negative control (DCPS).** Without the not-halted fact, the body reaches the `debug` call. -/
theorem dcps_body_run_of_halted {s : State} (h : haltedAt s.regs = true) (target : BitVec 2) (bti : Bool) :
    (DebugChange.body target bti).run s = (EodCases.eodW bti (DebugChange.finish target)).run s := by
  simp only [DebugChange.body, Prog.run_test, h, ↓reduceIte]

/-- **Negative control (HLT).** With halting allowed, the program reaches the `debug` call. -/
theorem hlt_prog_test_of_allowed {s : State} (h : HaltControl.allowed s.regs = true) (bti : Bool) :
    (Prog.test (fun t => HaltControl.allowed t.regs) (Forms.System.markCompatible bti HaltControl.finish)
      (EodCases.eodW bti HaltControl.undefinedExit)).run s =
      (Forms.System.markCompatible bti HaltControl.finish).run s := by
  simp only [Prog.run_test, h, ↓reduceIte]

/-- **Negative control (DSB).** Inside a transaction, DSB reaches the `failDsbTransaction` call. -/
theorem dsb_prog_run_of_inTransaction {s : State} (h : DsbBody.inTransaction s.regs = true) (domain : MBReqDomain)
    (nxs : Bool) (types : MBReqTypes) :
    (DsbBody.prog .DSBAlias_DSB domain nxs types).run s =
      (Prog.call (fun _ => .failDsbTransaction) (fun _ => .done)).run s := by
  simp only [DsbBody.prog, Prog.run_test, h, ↓reduceIte]

end


end IsaWitness.Std.Cycle.Proof
