/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.AbortTarget

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Exception.Drive
open IsaWitness.Std.Kit.StepRuntime

namespace IsaWitness.Std.Exception
set_option autoImplicit false

omit hPR in
private theorem dataSyndrome_record (s : State) (fault : FaultRecord) (va : BitVec 64) (target :
    BitVec 2)
    (shape : TranslationFaultShape fault) (noPfar : featureAt s.regs .FEAT_PFAR = false) :
    ∃ record final, AArch64_AbortSyndrome .Exception_DataAbort fault va target s = .ok record final
        ∧
      record.exceptype = .Exception_DataAbort ∧ record.pavalid = false ∧ record.vaddress = va := by
  obtain ⟨seed, ⟨u, created, same, _, _, _⟩, kind, _⟩ := excSyndrome_keeps .Exception_DataAbort s
  have pfar : HavePFAR () u = .ok false u := by rw [HavePFAR, feature_run, same, noPfar]
  have notTag : (fault.statuscode == .Fault_TagCheck) = false := by
    rcases shape.code with code | code | code | code | code <;> rw [code] <;> rfl
  have notNone : (fault.statuscode != .Fault_None) = true := by
    rcases shape.code with code | code | code | code | code <;> rw [code] <;> rfl
  obtain ⟨⟨syndrome, extended⟩, t, built, _⟩ := faultSyndrome_runs u fault false true shape
  have ipa : ∃ flag, IPAValid fault t = .ok flag t := by
    unfold IPAValid
    simp only [notNone, ArmFull.assert, PreSail.assert, ite_true, pure_bind]
    exact ⟨_, rfl⟩
  obtain ⟨flag, checkedIPA⟩ := ipa
  let record := { seed with
    pavalid := false
    syndrome := syndrome
    syndrome2 := extended
    vaddress := Sail.BitVec.zeroExtend va 64 }
  let result := if flag then
      { record with
        ipavalid := true
        NS := if fault.ipaddress.paspace == .PAS_NonSecure then 1#1 else 0#1
        ipaddress := fault.ipaddress.address }
    else {record with ipavalid := false}
  have dataSide :
      (Exception.Exception_DataAbort == Exception.Exception_DataAbort ||
        (Exception.Exception_DataAbort == Exception.Exception_NV2DataAbort ||
          (Exception.Exception_DataAbort == Exception.Exception_Watchpoint ||
            Exception.Exception_DataAbort == Exception.Exception_NV2Watchpoint))) = true := rfl
  refine ⟨result, t, ?_, ?_, ?_, ?_⟩
  · unfold AArch64_AbortSyndrome
    simp only [bind, EStateM.bind, created, pfar, Bool.not_false, pure, EStateM.pure, ite_true,
      dataSide, built, notTag, Bool.false_eq_true, ite_false, checkedIPA, result, record]
  · cases flag <;> exact kind
  · cases flag <;> rfl

  · cases flag <;> rfl

/-- The model supplies the actual data-abort record at the routed EL1/EL2 entry.
The release profile leaves PFAR disabled, and the IPA-valid flag is retained as produced. -/
theorem dataAbort_handoff_with_far (va : BitVec 64) (fault : FaultRecord) (s : State)
    (user : Debug.UserCtx s) (shape : TranslationFaultShape fault)
    (data : (fault.access.acctype == .AccessType_IFETCH) = false)
    (noNv2 : featureAt s.regs .FEAT_NV2 = false) (noPfar : featureAt s.regs .FEAT_PFAR = false) :
    Lead (AArch64_Abort va fault) s (fun action => ∃ record : ExceptionRecord,
      record.exceptype = .Exception_DataAbort ∧ record.pavalid = false ∧
      record.vaddress = va ∧ action = (take_exception (some fault) >>= fun _ =>
        AArch64_TakeException (abortTarget (el2Enabled s).1
          ((Register.HCR_EL2.get s.regs).getLsbD 27) false) record s.regs._PC 0)) := by
  unfold AArch64_Abort
  refine lr (same_refl' s) (rq_isDebugException s fault shape) fun t same => ?_
  have hg : (fault.gpcf.gpf != GPCF.GPCF_None) = false := by rw [shape.noGpc]; rfl
  simp only [Bool.false_eq_true, ite_false, hg, pure_bind, data]
  have atUser : Debug.UserCtx t := userCtx_congr user same.1
  have pc : t.regs._PC = s.regs._PC := by rw [same.1]
  have el2 : (el2Enabled t).1 = (el2Enabled s).1 :=
    el2Enabled_congr s t same.1 user.noAArch32Above.2.2
  have route : Register.HCR_EL2.get t.regs = Register.HCR_EL2.get s.regs := by rw [same.1]
  have nv2 : RQ t (HaveNV2Ext ()) false := by
    have exactRun := rq_nv2 t
    rwa [same.1, noNv2] at exactRun
  refine lead_mono (dataAbortEntryV21 va fault t _ false _ shape.noGpc (Or.inl atUser.el0)
    (rq_isExternalAbort t fault shape) nv2 (rq_rme t)
    (rq_el2Enabled t atUser.noAArch32Above.2.2) (rq_isSecondStage t fault shape)
    (fun u before => keeps_absyn _ _ _ _ u (userCtx_congr atUser before.1) shape)) ?_
  rintro _ ⟨actual, u, frame, ⟨returned, ran, _, _, _, _⟩, rfl⟩
  obtain ⟨record, final, sourceEq, kind, valid, far⟩ := dataSyndrome_record u fault va _ shape
    (by rw [frame.1, same.1]; exact noPfar)
  have equal := (EStateM.Result.ok.inj (sourceEq.symm.trans ran)).1
  subst actual
  exact ⟨record, kind, valid, far, by rw [pc, el2, route]⟩


/-- The model supplies the actual data-abort record at the routed EL1/EL2 entry.
The release profile leaves PFAR disabled, and the IPA-valid flag is retained as produced. -/
theorem dataAbort_handoff_with_record (va : BitVec 64) (fault : FaultRecord) (s : State)
    (user : Debug.UserCtx s) (shape : TranslationFaultShape fault)
    (data : (fault.access.acctype == .AccessType_IFETCH) = false)
    (noNv2 : featureAt s.regs .FEAT_NV2 = false) (noPfar : featureAt s.regs .FEAT_PFAR = false) :
    Lead (AArch64_Abort va fault) s (fun action => ∃ record : ExceptionRecord,
      record.exceptype = .Exception_DataAbort ∧ record.pavalid = false ∧
      action = (take_exception (some fault) >>= fun _ =>
        AArch64_TakeException (abortTarget (el2Enabled s).1
          ((Register.HCR_EL2.get s.regs).getLsbD 27) false) record s.regs._PC 0)) := by
  refine lead_mono (dataAbort_handoff_with_far va fault s user shape data noNv2 noPfar) ?_
  rintro _ ⟨record, kind, valid, _, action⟩
  exact ⟨record, kind, valid, action⟩

end IsaWitness.Std.Exception
