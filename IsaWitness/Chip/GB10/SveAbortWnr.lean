/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.Std.Arch.Exception.Internal.Head5
public import IsaWitness.Std.Arch.Exception.Internal.AbortTarget
public import IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Arch.Exception.Internal.DataAbortRecord
import all IsaWitness.Std.Arch.Exception.Internal.AbortHandoff

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Exception.Drive
open IsaWitness.Std.Kit.StepRuntime IsaWitness.Std.Exception
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 14000

-- Adapted from the scalar read proof in Cycle/Kit/Pilot/Defs/Ldr.
private theorem bv25_updateSubrange_5_0_bit6 (v : BitVec 25) (w : BitVec 6) :
    (Sail.BitVec.updateSubrange v 5 0 w).getLsbD 6 = v.getLsbD 6 := by
  simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange']

private theorem bv25_update_ne_bit6 (v : BitVec 25) (idx : Nat) (b : BitVec 1) (hne : idx ≠ 6) :
    (BitVec.update v idx (Bit b)).getLsbD 6 = v.getLsbD 6 := by
  simp [BitVec.update, Bit, BitVec.updateSubrange']
  by_cases hlt : 6 < idx
  · simp [hlt]
  · have hge : 1 ≤ 6 - idx := by omega
    have hne0 : 6 - idx ≠ 0 := by omega
    have hblt : (6 <b idx) = false := by simp [hlt]
    simp [hblt, hne0, BitVec.getLsbD_of_ge _ _ hge]

private theorem bv25_update_bit6 (v : BitVec 25) (b : Bool) :
    (BitVec.update v 6 (Bit (if b then 1#1 else 0#1))).getLsbD 6 = b := by
  cases b <;> simp [BitVec.update, Bit, BitVec.updateSubrange'] <;> rfl

private theorem faultSyndrome_wnr_of_ok (s t : IsaWitness.Std.State) (fault : FaultRecord) (r : BitVec 25 × BitVec 24)
    (hf : TranslationFaultShape fault)
    (hSve : fault.access.acctype = .AccessType_SVE)
    (hNoAtomic : fault.access.atomicop = false)
    (hrun : AArch64_FaultSyndrome true fault false s = .ok r t) :
    r.1.getLsbD 6 = fault.write := by
  have hNotNone : (bne fault.statuscode .Fault_None) = true := by
    rcases hf.code with h | h | h | h | h <;> rw [h] <;> rfl
  have hNotSyncExt : (BEq.beq fault.statuscode .Fault_SyncExternal) = false := by
    rcases hf.code with h | h | h | h | h <;> rw [h] <;> rfl
  have hNotHWAF : (BEq.beq fault.statuscode .Fault_HWUpdateAccessFlag) = false := by
    rcases hf.code with h | h | h | h | h <;> rw [h] <;> rfl
  have hNotExcl : (BEq.beq fault.statuscode .Fault_Exclusive) = false := by
    rcases hf.code with h | h | h | h | h <;> rw [h] <;> rfl
  have hNotGcs : (BEq.beq fault.access.acctype .AccessType_GCS) = false := by rw [hSve]; rfl
  have hNotNv2 : (BEq.beq fault.access.acctype .AccessType_NV2) = false := by rw [hSve]; rfl
  have hNotDc : (BEq.beq fault.access.acctype .AccessType_DC) = false := by rw [hSve]; rfl
  have hNotIc : (BEq.beq fault.access.acctype .AccessType_IC) = false := by rw [hSve]; rfl
  have hNotAt : (BEq.beq fault.access.acctype .AccessType_AT) = false := by rw [hSve]; rfl
  unfold AArch64_FaultSyndrome at hrun
  simp only [hNotNone, ArmFull.assert, PreSail.assert, ite_true, pure_bind] at hrun
  obtain ⟨w1, u1, _, h1⟩ := IsaWitness.Std.Exception.bind_ok hrun
  obtain ⟨iss1, u2, _, h2⟩ := IsaWitness.Std.Exception.bind_ok h1
  obtain ⟨⟨iss2, iss2'⟩, u3, h3a, h3b⟩ := IsaWitness.Std.Exception.bind_ok h2
  -- Extract iss2.getLsbD 6 = fault.write from h3a
  have hiss2_6 : iss2.getLsbD 6 = fault.write := by
    obtain ⟨w4, u2a, _, h3a1⟩ := IsaWitness.Std.Exception.bind_ok h3a
    obtain ⟨⟨iss_a, _⟩, u2b, _, h3a2⟩ := IsaWitness.Std.Exception.bind_ok h3a1
    obtain ⟨w16, u2c, _, h3a3⟩ := IsaWitness.Std.Exception.bind_ok h3a2
    obtain ⟨w18, u2d, _, h3a4⟩ := IsaWitness.Std.Exception.bind_ok h3a3
    obtain ⟨iss_b, u2e, _, h3a5⟩ := IsaWitness.Std.Exception.bind_ok h3a4
    simp only [hNotDc, hNotIc, hNotAt, Bool.or_false, Bool.false_eq_true, ite_false,
      hNotHWAF, hNotExcl, hNoAtomic, pure_bind] at h3a5
    simp only [Pure.pure, EStateM.pure] at h3a5
    injection h3a5 with hpair _
    injection hpair with hissEq _
    rw [← hissEq]
    generalize hk : BitVec.update iss_b 6 (Bit (if fault.write then 1#1 else 0#1)) = k
    have bitSix : k.getLsbD 6 = fault.write := by rw [← hk, bv25_update_bit6]
    split
    · split
      · rw [bv25_update_ne_bit6 _ 21 _ (by decide), bitSix]
      · exact bitSix
    · exact bitSix
  obtain ⟨w24, u4, _, h4⟩ := IsaWitness.Std.Exception.bind_ok h3b
  obtain ⟨w25, u5, _, h5⟩ := IsaWitness.Std.Exception.bind_ok h4
  simp only [Pure.pure, EStateM.pure] at h5
  injection h5 with hrEq _
  rw [← hrEq]
  dsimp only
  rw [bv25_updateSubrange_5_0_bit6, bv25_update_ne_bit6 _ 7 _ (by decide)]
  split
  · rw [bv25_update_ne_bit6 _ 9 _ (by decide)]; exact hiss2_6
  · exact hiss2_6

private theorem faultSyndrome_wnr (s : IsaWitness.Std.State) (fault : FaultRecord) (hf : TranslationFaultShape fault)
    (hSve : fault.access.acctype = .AccessType_SVE)
    (hNoAtomic : fault.access.atomicop = false) :
    ∃ r t, AArch64_FaultSyndrome true fault false s = .ok r t ∧ r.1.getLsbD 6 = fault.write := by
  obtain ⟨r, t, hrun, _⟩ := faultSyndrome_runs s fault false true hf
  exact ⟨r, t, hrun, faultSyndrome_wnr_of_ok s t fault r hf hSve hNoAtomic hrun⟩

private theorem dataSyndrome_record_wnr (s : IsaWitness.Std.State) (fault : FaultRecord) (va : BitVec 64) (target : BitVec 2)
    (shape : TranslationFaultShape fault) (noPfar : featureAt s.regs .FEAT_PFAR = false)
    (hSve : fault.access.acctype = .AccessType_SVE)
    (hNoAtomic : fault.access.atomicop = false) :
    ∃ record final, AArch64_AbortSyndrome .Exception_DataAbort fault va target s = .ok record final ∧
      record.exceptype = .Exception_DataAbort ∧ record.pavalid = false ∧
      record.vaddress = va ∧ record.syndrome.getLsbD 6 = fault.write := by
  obtain ⟨seed, ⟨u, created, same, _, _, _⟩, kind, _⟩ := excSyndrome_keeps .Exception_DataAbort s
  have pfar : HavePFAR () u = .ok false u := by rw [HavePFAR, feature_run, same, noPfar]
  have notTag : (fault.statuscode == .Fault_TagCheck) = false := by
    rcases shape.code with code | code | code | code | code <;> rw [code] <;> rfl
  have notNone : (fault.statuscode != .Fault_None) = true := by
    rcases shape.code with code | code | code | code | code <;> rw [code] <;> rfl
  obtain ⟨⟨syndrome, extended⟩, t, built, hWnr⟩ := faultSyndrome_wnr u fault shape hSve hNoAtomic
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
    else { record with ipavalid := false }
  have dataSide :
      (ArmFull.Exception.Exception_DataAbort == ArmFull.Exception.Exception_DataAbort ||
        (ArmFull.Exception.Exception_DataAbort == ArmFull.Exception.Exception_NV2DataAbort ||
          (ArmFull.Exception.Exception_DataAbort == ArmFull.Exception.Exception_Watchpoint ||
            ArmFull.Exception.Exception_DataAbort == ArmFull.Exception.Exception_NV2Watchpoint))) = true := rfl
  refine ⟨result, t, ?_, ?_, ?_, ?_, ?_⟩
  · unfold AArch64_AbortSyndrome
    simp only [bind, EStateM.bind, created, pfar, Bool.not_false, pure, EStateM.pure, ite_true,
      dataSide, built, notTag, Bool.false_eq_true, ite_false, checkedIPA, result, record]
  · cases flag <;> exact kind
  · cases flag <;> rfl
  · cases flag <;> change Sail.BitVec.zeroExtend va 64 = va <;> simp [Sail.BitVec.zeroExtend]
  · cases flag <;> exact hWnr

public theorem sve_abort_wnr (va : BitVec 64) (fault : FaultRecord) (s : IsaWitness.Std.State)
    (user : Debug.UserCtx s) (shape : TranslationFaultShape fault)
    (hSve : fault.access.acctype = .AccessType_SVE)
    (hNoAtomic : fault.access.atomicop = false)
    (noNv2 : featureAt s.regs .FEAT_NV2 = false) (noPfar : featureAt s.regs .FEAT_PFAR = false) :
    Lead (AArch64_Abort va fault) s (fun action => ∃ record : ExceptionRecord,
      record.exceptype = .Exception_DataAbort ∧ record.pavalid = false ∧
      record.vaddress = va ∧ record.syndrome.getLsbD 6 = fault.write ∧
      action = (take_exception (some fault) >>= fun _ =>
        AArch64_TakeException (abortTarget (el2Enabled s).1
          ((Register.HCR_EL2.get s.regs).getLsbD 27) false) record s.regs._PC 0)) := by
  have data : (fault.access.acctype == .AccessType_IFETCH) = false := by rw [hSve]; rfl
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
  obtain ⟨record, final, sourceEq, kind, valid, hva, hwnr⟩ := dataSyndrome_record_wnr u fault va _ shape
    (by rw [frame.1, same.1]; exact noPfar) hSve hNoAtomic
  have equal := (EStateM.Result.ok.inj (sourceEq.symm.trans ran)).1
  subst actual
  exact ⟨record, kind, valid, hva, hwnr, by rw [pc, el2, route]⟩

end IsaWitness.Chip.GB10
