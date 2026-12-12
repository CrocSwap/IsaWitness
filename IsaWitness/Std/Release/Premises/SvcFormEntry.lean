/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Release.Premises.SvcDecoded
public import IsaWitness.Std.Release.Premises.SvcRunAgree
public import IsaWitness.Std.Release.Premises.ApiV2357S
public import IsaWitness.Std.Release.Premises.FetchProjection
public import IsaWitness.Std.Cycle.Proof.EntryExecCases
public import IsaWitness.Std.Cycle.Proof.S3SeeRaiserCensus
public import IsaWitness.Std.Cycle.Proof.S3DrawsInventoryFree
public import IsaWitness.Std.Cycle.Proof.S3CallNoSeeProof
public import IsaWitness.Std.Cycle.Proof.PilotAddImm
import all IsaWitness.Std.Cycle.Proof.EntryExecCases
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Defs.ProgRun

/-!
# SVC cycle lift (pipeline A40 SvcCycleLift, burn-5)

`svc_formEntry`: a cycle from L1 start premises whose observed word is an SVC word (`Boundary.cycleSvcWord s ≠ none`)
and whose run is a form entry (`FormEntry`, from pipeline's `entry_exec_cases`) ends with the start projection,
up to a PC rewind `k ∈ {0, 4}`: `k = 4` for the supervisor call, `k = 0` for the BTI exception and the EL2 SVC
trap (both report the SVC itself). The decoded form is the SVC form (directly; a SEE retry is impossible because
the SVC program raises no `Error_See`). An untaken error (UNDEFINED / UNPREDICTABLE) leaves the start projection
(`svc_run_agree`); a taken exit ends in `SvcEnd`, whose synchronous end is the cycle's end.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Std.Release
set_option autoImplicit false

public section

theorem svc_formEntry (real : Type) [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor} (start : L1CycleStartPremises357S inv s c acc)
    (hw : Boundary.cycleSvcWord s ≠ none) (h : FormEntry real inv s t) :
    ∃ k : BitVec 64, (k = 0#64 ∨ k = 4#64) ∧ { projRegs t with pc := (projRegs t).pc - k } = projRegs s := by
  obtain ⟨sF, sX, drawn, w, sExec, u, d, cs, hReach, hform, hcase⟩ := h
  have H := start.toS3Hyp
  have a64 : s.regs.PSTATE.nRW = 0#1 := (userReadyCycle_to_stepReady H.ready H.hnoReset).user.aarch64
  have hsvc := svcWord_of_reachExec a64 H.hnoReset hw hReach
  have canon := start.word.invCanon
  obtain ⟨hcs, -, hsel⟩ := hform
  have hX : sExec = sX ∧ classify inv w = some d := by
    rcases hsel with ⟨hcl, e⟩ | ⟨d0, c0, e, hcl0, hc0, -, hrun0, hsee, -, -⟩
    · exact ⟨e, hcl⟩
    · exfalso
      obtain ⟨hf0, hw0⟩ := decoded_svc canon hsvc hcl0
      obtain ⟨f0, W0, inInv0, x0⟩ := d0
      dsimp only at hf0 hw0 c0 hc0 hrun0
      subst hf0
      obtain rfl := eq_of_heq hw0
      have hns := (S3SeeRaiserCensus.noSee_fullInventory _ _ fullInventory_svc (by decide) real c0 hc0 x0).run
        (CallNoSee.primNoSee_of CallNoSee.modelCallsNoSee)
        (S3PartTakenCensusV2.drawsSafe_fullInventory_free _ _ fullInventory_svc real c0 hc0 x0) hrun0
      rw [hns] at hsee
      cases hsee
  obtain ⟨rfl, hcl⟩ := hX
  obtain ⟨hf, hW⟩ := decoded_svc canon hsvc hcl
  clear hcl
  obtain ⟨f, W, inInv, x⟩ := d
  dsimp only at hf hW cs hcs hcase
  subst hf
  obtain rfl := eq_of_heq hW
  obtain ⟨hXinv, ha64X, -⟩ := reachExec_execInv_base H.toS3HypBase hReach
  have hP : ExecInvP svcFp sExec sExec := execInvP_start ⟨hXinv, Exception.restore_self svcFp sExec.regs⟩
  have hCh := S3PartTakenCensusV2.drawsSafe_fullInventory_free _ _ fullInventory_svc real cs hcs x
  have R := svc_run_agree real ha64X cs hcs x hCh hP
  have hp := projRegs_of_reachExec H.toS3HypBase hReach
  rcases hcase with ⟨e, hrun, hundef, -, -, hpt⟩ | ⟨hrun, -, hend⟩
  · rw [hrun] at R
    have hnt : IsExceptionTaken e = false := by
      cases e <;> simp_all [IsUNDEFINED, IsUNPREDICTABLE, IsExceptionTaken]
    obtain ⟨-, hR⟩ := R
    simp only [hnt, Bool.false_eq_true, ite_false] at hR
    refine ⟨0#64, Or.inl rfl, ?_⟩
    rw [BitVec.sub_zero]
    exact hpt.trans ((projRegs_of_agree hR.2).trans hp)
  · rw [hrun] at R
    obtain ⟨-, hR⟩ := R
    simp only [IsExceptionTaken, ite_true] at hR
    obtain ⟨-, t', hSE, -, k, hk, hpr⟩ := hR
    have ht : t' = t := by
      have e := hSE.1.symm.trans hend.1
      simp only [EStateM.Result.ok.injEq, true_and] at e
      exact e
    subst ht
    exact ⟨k, hk, hpr.trans hp⟩

end

end IsaWitness.Std.Release
