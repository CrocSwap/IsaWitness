/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.EntryAbortRoute.Defs
public import IsaWitness.ModelIface.Arch.Exception.Internal.AbortHandoff

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

/-! The actual instruction-abort prefix, with a continuation at the exception-entry cut. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception.Drive

namespace IsaWitness.Std.Exception

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

theorem instructionAbortSyndrome_fields (va : BitVec 64) (fault : FaultRecord) (target : BitVec 2)
    (s t : State) (rec : ExceptionRecord) (shape : TranslationFaultShape fault)
    (noPfar : featureAt s.regs .FEAT_PFAR = false)
    (hr : AArch64_AbortSyndrome .Exception_InstructionAbort fault va target s = .ok rec t) :
    rec.exceptype = .Exception_InstructionAbort ∧ rec.pavalid = false := by
  obtain ⟨base, ⟨u, baseRun, baseRegs, _, _, _⟩, baseKind, _⟩ :=
    excSyndrome_keeps .Exception_InstructionAbort s
  have tag : (fault.statuscode == .Fault_TagCheck) = false := by
    rcases shape.code with h | h | h | h | h <;> rw [h] <;> decide
  have d : (Exception.Exception_InstructionAbort == .Exception_DataAbort ||
      (Exception.Exception_InstructionAbort == .Exception_NV2DataAbort ||
      (Exception.Exception_InstructionAbort == .Exception_Watchpoint ||
        Exception.Exception_InstructionAbort == .Exception_NV2Watchpoint))) = false := rfl
  have off : HavePFAR () u = .ok false u := by simp [HavePFAR, feature_run, baseRegs, noPfar]
  simp only [AArch64_AbortSyndrome, bind, EStateM.bind, baseRun, d, off, Bool.not_false, ite_true,
    IsaWitness.Std.Regime.pure_apply, tag, Bool.false_eq_true, ite_false] at hr
  cases fs : AArch64_FaultSyndrome false fault false u with
  | error e v => simp [fs] at hr
  | ok vals v =>
    simp only [fs, bind, EStateM.bind, IsaWitness.Std.Regime.pure_apply] at hr
    cases ipa : IPAValid fault v with
    | error e w => simp [ipa] at hr
    | ok value w =>
      cases value <;> simp only [ipa, Bool.false_eq_true, ite_false, ite_true,
          IsaWitness.Std.Regime.pure_apply,
        EStateM.Result.ok.injEq] at hr
      all_goals
        obtain ⟨h, _⟩ := hr
        rw [← h]
        exact ⟨baseKind, rfl⟩

-- This continuation form uses the same routing steps as instrAbortEntry.
set_option hygiene false in
local macro "wsimp" : tactic =>
    `(tactic| (try simp (config := { decide := true }) only [ite_true, ite_false,
  Bool.false_eq_true, pure_bind, bind_assoc, Bool.true_and, Bool.false_and, Bool.and_true,
      Bool.and_false, Bool.or_true,
  Bool.or_false, Bool.true_or, Bool.false_or, hEL, hcr_tge_beq, htg, hgpf, EL0, EL1, EL2, EL3,
      abortTarget,
  show (GPCF.GPCF_None == GPCF.GPCF_Fail) = false from rfl]))

set_option hygiene false in
local macro "kstep" : tactic => `(tactic| first
  | with_reducible exact keeps_pure _ _
  | with_reducible refine kr (by assumption) hE2 fun _ _ => ?_
  | with_reducible refine kr (by assumption) hS2 fun _ _ => ?_
  | with_reducible refine kr (by assumption) hRME fun _ _ => ?_
  | with_reducible refine kr (by assumption) hEA fun _ _ => ?_
  | with_reducible refine kr (by assumption) (rq_read_pstate s) fun _ _ => ?_
  | with_reducible refine kr (by assumption) (rq_read_hcr s) fun _ _ => ?_)

theorem instructionAbortRoute_agrees :
    instructionAbortRoute AArch64_TakeException = AArch64_InstructionAbort := by
  unfold instructionAbortRoute AArch64_InstructionAbort
  rfl

set_option maxHeartbeats 400000 in
theorem instructionAbortRoute_lead (next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM
    Unit)
    (va : BitVec 64) (fault : FaultRecord) (s : State) (el2 s2 rme df : Bool)
    (hgpf : fault.gpcf.gpf = .GPCF_None) (hel : s.regs.PSTATE.EL = 0#2 ∨ s.regs.PSTATE.EL = 1#2)
    (hAE : fault.statuscode ≠ .Fault_AsyncExternal)
    (hEA : RQ s (IsExternalAbort__1 fault) false) (hDF : RQ s (HaveDoubleFaultExt ()) df)
    (hRME : RQ s (HaveRME ()) rme) (hE2 : RQ s (EL2Enabled ()) el2) (hS2 : RQ s (IsSecondStage
        fault) s2)
    (hAS : ∀ t, Same s t → ∃ rec, Keeps (AArch64_AbortSyndrome .Exception_InstructionAbort fault va
        (abortTarget el2 ((Register.HCR_EL2.get s.regs).getLsbD 27) s2)) t rec) :
    Lead (instructionAbortRoute next va fault) s (fun Y => ∃ (rec : ExceptionRecord) (u : State),
      Same s u ∧ Keeps (AArch64_AbortSyndrome .Exception_InstructionAbort fault va
        (abortTarget el2 ((Register.HCR_EL2.get s.regs).getLsbD 27) s2)) u rec ∧
      Y = (take_exception (some fault) >>= fun _ =>
        next (abortTarget el2 ((Register.HCR_EL2.get s.regs).getLsbD 27) s2) rec s.regs._PC 0)) :=
            by
  generalize htg : (Register.HCR_EL2.get s.regs).getLsbD 27 = tge at hAS ⊢
  unfold instructionAbortRoute
  refine lr_ex (same_refl' s) (draw_ex 875 _ (fun l t => ⟨_, rfl⟩) s) fun _ t1 e1 => ?_
  refine lr e1 hDF fun t2 e2 => ?_
  have hae : (fault.statuscode != Fault.Fault_AsyncExternal) = true := by
    cases h : fault.statuscode <;> first | rfl | exact False.elim (hAE h)
  cases df <;> simp only [ite_true, ite_false, Bool.false_eq_true, ArmFull.assert, PreSail.assert,
      hae, pure_bind]
  all_goals
    refine lr_ex e2 (draw_ex 876 _ (fun l t => ⟨_, rfl⟩) t2) fun _ t3 e3 => ?_
    refine lr e3 hEA fun t4 e4 => ?_
    simp only [Bool.false_eq_true, ite_false]
    refine lr_keep e4 (v := abortTarget el2 tge s2) ?_ fun t5 e5 => ?_
    · rcases hel with hEL | hEL
      all_goals
        cases el2
        · repeat (wsimp; kstep)
        · cases tge
          · cases s2 <;> repeat (wsimp; kstep)
          · repeat (wsimp; kstep)
    refine lr_keep e5 (thisInstrAddr_keeps t5) fun t6 e6 => ?_
    have hpc : t5.regs._PC = s.regs._PC := by rw [e5.1]
    rw [hpc]
    refine lr_ex e6 (draw_ex 877 _ (fun l t => ⟨_, rfl⟩) t6) fun _ t7 e7 => ?_
    refine lr (v := false) e7 (fun t et => kr et hEA fun u _ => by
      simp only [Bool.false_eq_true, ite_false]; exact keeps_pure _ _) fun t8 e8 => ?_
    simp only [Bool.false_eq_true, ite_false]
    obtain ⟨rec, hrec⟩ := hAS t8 e8
    refine lr_keep e8 hrec fun t9 e9 => ?_
    exact lead_refl _ _ _ ⟨rec, t8, e8, hrec, rfl⟩


end IsaWitness.Std.Exception

