/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.AbortHandoff

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

/-! L1 #6 (P3): the abort hand-off with its routed level. `abort_handoff` keeps the level
existential; here it is
`abortTarget (EL2Enabled) TGE false` (a stage-1 fault), so EL2 arises only under `EL2Enabled`
(census row 591). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.StepRuntime IsaWitness.Std.Debug.Off IsaWitness.Std.Exception.Drive
namespace IsaWitness.Std.Exception
set_option autoImplicit false

theorem abort_handoff_target (va : BitVec 64) (fault : FaultRecord) (s : State) (hu : Debug.UserCtx
    s)
    (hf : TranslationFaultShape fault) (hnv2 : featureAt s.regs .FEAT_NV2 = false) :
    Lead (AArch64_Abort va fault) s (fun Y => ∃ rec : ExceptionRecord,
      Y = (take_exception (some fault) >>= fun _ =>
        AArch64_TakeException (abortTarget (IsaWitness.Std.Regime.el2Enabled s).1
          ((Register.HCR_EL2.get s.regs).getLsbD 27) false) rec s.regs._PC 0)) := by
  unfold AArch64_Abort
  refine lr (same_refl' s) (rq_isDebugException s fault hf) fun t1 e1 => ?_
  have hu1 : Debug.UserCtx t1 := userCtx_congr hu e1.1
  have hg : (fault.gpcf.gpf != GPCF.GPCF_None) = false := by rw [hf.noGpc]; rfl
  simp only [Bool.false_eq_true, ite_false, hg, pure_bind]
  have hpc : t1.regs._PC = s.regs._PC := by rw [e1.1]
  have hel : t1.regs.PSTATE.EL = 0#2 ∨ t1.regs.PSTATE.EL = 1#2 := Or.inl hu1.el0
  have h3 : featureAt t1.regs .FEAT_AA32EL3 = false := hu1.noAArch32Above.2.2
  have hE : (IsaWitness.Std.Regime.el2Enabled t1).1 = (IsaWitness.Std.Regime.el2Enabled s).1 :=
    el2Enabled_congr s t1 e1.1 (by rw [← e1.1]; exact h3)
  have hH : Register.HCR_EL2.get t1.regs = Register.HCR_EL2.get s.regs := by rw [e1.1]
  split
  · refine lead_mono (instrAbortEntry va fault t1 _ false _ _ hf.noGpc hel ?_ (rq_isExternalAbort t1
      fault hf)
      (rq_dfault t1) (rq_rme t1) (rq_el2Enabled t1 h3) (rq_isSecondStage t1 fault hf)
      (fun t e => keeps_absyn _ _ _ _ t (userCtx_congr hu1 e.1) hf)) ?_
    · rcases hf.code with hc | hc | hc | hc | hc <;> rw [hc] <;> intro h <;> cases h
    · rintro Y ⟨rec, u, -, -, rfl⟩
      exact ⟨rec, by rw [hpc, hE, hH]⟩
  · have hn : RQ t1 (HaveNV2Ext ()) false := by
      have := rq_nv2 t1; rwa [show featureAt t1.regs .FEAT_NV2 = false by rw [e1.1]; exact hnv2]
          at this
    refine lead_mono (dataAbortEntryV21 va fault t1 _ false _ hf.noGpc hel (rq_isExternalAbort t1
        fault hf) hn
      (rq_rme t1) (rq_el2Enabled t1 h3) (rq_isSecondStage t1 fault hf)
      (fun t e => keeps_absyn _ _ _ _ t (userCtx_congr hu1 e.1) hf)) ?_
    rintro Y ⟨rec, u, -, -, rfl⟩
    exact ⟨rec, by rw [hpc, hE, hH]⟩

/-- The abort target is EL2 only when EL2 is enabled. -/
theorem abortTarget_el2 (el2En tge s2 : Bool) (h : abortTarget el2En tge s2 = 2#2) : el2En = true :=
    by
  cases el2En <;> simp_all [abortTarget]

end IsaWitness.Std.Exception
