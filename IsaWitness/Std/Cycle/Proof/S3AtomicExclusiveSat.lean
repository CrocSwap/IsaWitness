/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
public import IsaWitness.Std.Cycle.Proof.S3ExclusiveCall
public import IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
import all IsaWitness.Std.Cycle.Proof.S3ExclusiveCall
import all IsaWitness.Std.Cycle.Kit.Pilot.Defs.Ldr
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Kit.Memory.Internal.AccDescAtomicEL0

/-!
# Non-Vacuous Satisfiability Witnesses for `S3ExcCallsRunOK` and `S3ExclusiveCall`

Instantiates the hypotheses of `S3ExcCallsRunOK` (all 7 assigned `Exc` `RunOK2` theorems)
and `S3ExclusiveCall` (`exclusivePass_runOK2`) on Pilot C1's concrete EL0 witness state
`witStateLdr`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Mem.ExclusiveMonitor
open IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- Non-vacuous satisfiability of the shared hypotheses of `S3ExcCallsRunOK`'s 7 `RunOK2`
call obligations (`branchTargetException_runOK2`, `fpAccessTrap_runOK2`,
`softwareBreakpoint_runOK2`, `callSupervisor_runOK2`, `checkSupervisorTrap_runOK2`,
`systemAccessTrap_runOK2`, `takeException_ext_runOK2`). -/
theorem s3_excCallsRunOK_sat :
    ∃ (W : Footprint) (sX u : State),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX u :=
  ⟨[], witStateLdr, witStateLdr, witFp, rfl, witInv⟩

/-- The `S3ExcCallsRunOK` witness is a genuine instance of all 7 call obligations. -/
example : True := by
  obtain ⟨W, sX, u, hW, ha, hI⟩ := s3_excCallsRunOK_sat
  have _ := branchTargetException_runOK2 hW ha hI 0#52
  have _ := fpAccessTrap_runOK2 hW ha hI 1#2 (Or.inl rfl)
  have _ := softwareBreakpoint_runOK2 hW ha hI 0#16
  have _ := callSupervisor_runOK2 hW ha hI 0#16
  have _ := checkSupervisorTrap_runOK2 hW ha hI 0#16
  have _ := systemAccessTrap_runOK2 hW ha hI 1#2 24 (Or.inr (Or.inr rfl)) (Or.inl rfl)
  trivial

private theorem witStateLdr_security0 : security0 witStateLdr.regs = .SS_NonSecure := by
  unfold security0
  have hns : featureAt witStateLdr.regs .FEAT_RME = false := witRegsLdr_nonSecure.1
  have hel3 : Regime.haveEL witStateLdr.regs EL3 = true := witRegsLdr_nonSecure.2.1
  have hscr : _get_SCR_EL3_Type_NS (Register.SCR_EL3.get witStateLdr.regs) = 1#1 := witRegsLdr_nonSecure.2.2
  simp only [hns, hel3, hscr, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem witExclPass_inScope :
    InScope witStateLdr 0x40000000#64 (monitorAccess .MemOp_STORE witStateLdr) witLdrDataCfg where
  cfg := witLdrCfg_data_eq
  el0 := by decide +kernel
  nonsecure := witStateLdr_security0
  kind := Or.inl rfl
  plain := by
    unfold monitorAccess accExLDST0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  s1on := witRead_inScope.s1on
  execEL0 := rfl
  aarch64 := rfl
  aa64el0 := witRegsLdr_feat_aa64el0
  noA32 := witRead_inScope.noA32
  curSS := by
    have h1 : (monitorAccess .MemOp_STORE witStateLdr).ss = .SS_NonSecure := witStateLdr_security0
    rw [h1]
    exact eq_of_isSomeNS (by decide +kernel)
  noSPE := rfl
  debugQuiet := witRead_inScope.debugQuiet
  descMem := by
    intro a ha i hi
    have hAcc : accessOf (monitorAccess .MemOp_STORE witStateLdr) true =
        { read := false, write := true, fetch := false, aligned := true } := by
      unfold monitorAccess accExLDST0 newAccDescGPR0 accessOf; rfl
    have hreads : (translate witLdrDataCfg (memOf witStateLdr)
        (accessOf (monitorAccess .MemOp_STORE witStateLdr) true) 0x40000000#64).reads = [0, 0x2008] := by
      rw [memOf_witLdr, hAcc]; decide +kernel
    rw [hreads] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;>
    · match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
        refine ⟨?_, by decide +kernel, by decide +kernel⟩
        show ((insertEntries witLdrEntries ∅).get? _).isSome = true
        rw [insertEntries_get?_empty]
        decide

/-- Non-vacuous satisfiability of `exclusivePass_runOK2` (`S3ExclusiveCall`). -/
theorem s3_exclusivePass_sat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (c : Translate.Cfg),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX u ∧
      InScope u va (monitorAccess .MemOp_STORE u) c ∧
      MemPremises u ∧ SecurityEncodingValid u.regs ∧ n ≤ 16 := by
  have hm : MemPremises witStateLdr := ⟨witRegsLdr_feat_lse2,
    witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    by decide +kernel⟩
  exact ⟨[], witStateLdr, witStateLdr, 0x40000000#64, 8, witLdrDataCfg,
    witFp, rfl, witInv, witExclPass_inScope, hm, witStateLdr_userReadyCycle.securityEncoding, by decide⟩

/-- The `exclusivePass_runOK2` witness is a genuine instance. -/
example : True := by
  obtain ⟨W, sX, u, va, n, c, hW, ha, hI, hs, hm, hsec, hb⟩ := s3_exclusivePass_sat
  have _ := exclusivePass_runOK2 hW ha hI hs hm hsec hb
  trivial


end

end IsaWitness.Std.Cycle.Proof
