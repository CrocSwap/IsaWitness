/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.DcVa.Zva
public import IsaWitness.Std.Cycle.Proof.DcVa.DcOutcomeP
import all IsaWitness.Std.Cycle.Proof.DcVa.Zva
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Model.Regime
import IsaWitness.Std.Arch.Memory.Internal.StoreProof
import IsaWitness.Std.Cycle.Proof.S3MemStateFacts
import IsaWitness.Std.Cycle.Proof.S3SysOpsWCall

/-! # DC ZVA's `AArch64_MemZero` in the census shape (SysInstrErrors item 6, ZVA)

`memZero_runOK2P`: `AArch64_MemZero _ Data` from an `ExecInvP` state keeps `ExecInvP` on its normal result. Its
only exception is the data abort after a faulting translation, which satisfies `TakenRegs sX`
(`dcAbort_takenRegs`). It follows `memZero_runOK2` / `dataMemZero_runOK2` step for step, under
`DcZeroTranslateContractP` (which also keeps the registers on the translation) in place of
`DcZeroTranslateContract`. Every normal step keeps the registers. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Regime

namespace IsaWitness.Std.Cycle.Proof.DcVa
set_option autoImplicit false

public section

variable {W : Footprint} {sX : State}

/-- One byte of the zeroed block at a census state: the store returns `Fault_None` and keeps `ExecInvP`. -/
theorem zvaByte_storeP (hB : DataMemoryBacked sX) {s : State} (hs : ExecInvP W sX s) (ad : AddressDescriptor)
    (acc : AccessDescriptor) (hok : ZvaByteOK sX ad.paddress.address) :
    ∃ st t, PhysMemWrite ad 1 acc none (Zeros (n := 8)) s = .ok st t ∧ IsFault__2 st = false ∧
      ExecInvP W sX t := by
  obtain ⟨st, t, hw, hF, ht⟩ := zvaByte_store hB hs.1 ad acc hok
  obtain ⟨st', t', hrun, _, _, hr, _⟩ :=
    Mem.Store.physMemWrite_run ad 1 acc (Zeros (n := 8)) s (by simp) hok.1
  rw [hw] at hrun
  cases hrun
  exact ⟨st, t, hw, hF, execInvP_of_regs hs ht hr⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- `dataMemZero_runOK2` in the census shape. -/
theorem dataMemZero_runOK2P (hB : DataMemoryBacked sX)
    (hM : Mem.Store.MemPremises sX) (hT : DcZeroTranslateContractP W sX) (hS : ZvaStoreFrame W sX)
    (regval : BitVec 64) (acc : AccessDescriptor) (t1 : State) (hu1 : ExecInvP W sX t1)
    (hdesc : DcZeroDesc t1.regs acc) :
    RunOK2 (ExecInvP W sX) (fun v => projRegs v = projRegs sX) (TakenRegs sX)
      (AArch64_DataMemZero regval (Align_bits regval ↑(zvaSize t1.regs)) acc (↑(zvaSize t1.regs)) t1) := by
  have hMteS : ∀ s, ExecInvW W sX s → HaveMTE2Ext () s = .ok false s := fun s hs => by
    rw [HaveMTE2Ext, feature_run, (execInvW_featureAt_eq hs _).trans hM.noMTE2]
  have hTmeS : ∀ s, ExecInvW W sX s → HaveTME () s = .ok false s := fun s hs => by
    rw [HaveTME, feature_run, (execInvW_featureAt_eq hs _).trans
      ((execInvW_featureAt_eq hu1.1 _).symm.trans hu1.1.1.1.2.1.1.2.1)]
  let t2 := bumpState 1677 t1
  have hu2 : ExecInvP W sX t2 := execInvP_of_regs hu1 (execInvW_same (s := t1) (t := t2) rfl rfl rfl hu1.1) rfl
  have hdesc2 : DcZeroDesc t2.regs acc := hdesc
  unfold AArch64_DataMemZero
  refine runOK2_bind_ok (s' := t2) rfl ?_
  refine runOK2_bind_ok (a := false) (s' := t2) (by rw [bind_okS (hMteS t2 hu2.1)]; rfl) ?_
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  refine runOK2_bind_ok (a := false) (s' := t2) (by rw [bind_okS (hMteS t2 hu2.1)]; rfl) ?_
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  obtain ⟨md, t3, hTr, hregs, hok, hfault⟩ :=
    hT acc (Align_bits regval ↑(zvaSize t1.regs)) ↑(zvaSize t1.regs) t2 hu2.1 hdesc2
  refine runOK2_bind_ok hTr ?_
  cases hF : IsFault md
  · have hu3 : ExecInvP W sX t3 := execInvP_of_regs hu2 (hok hF) hregs
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    refine runOK2_bind_ok (hTmeS t3 hu3.1) ?_
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    have hbytes := hS acc regval t2 md t3 hu2.1 hdesc2 hTr hF
    rw [bind_assoc]
    refine runOK2_forIn _ _ _ _
      (fun i b s => ExecInvP W sX s ∧ 0 ≤ i ∧ b.1.paddress.address = md.paddress.address + BitVec.ofNat 56 i.toNat)
      t3 ⟨hu3, by simp, by simp⟩ ?_ ?_
    · intro i b s hi hP
      obtain ⟨md', ms'⟩ := b
      obtain ⟨hs, hi0, haddr⟩ := hP
      simp only at haddr
      have hilt : i.toNat < zvaSize t1.regs := by
        simp [Membership.mem] at hi
        omega
      have hbyte : ZvaByteOK sX md'.paddress.address := by rw [haddr]; exact hbytes _ hilt
      obtain ⟨st, t, hw, hF2, ht⟩ := zvaByte_storeP hB hs md' acc hbyte
      refine ⟨({ md' with paddress := { md'.paddress with address := BitVec.addInt md'.paddress.address 1 } }, st),
        t, ?_, ht, by dsimp only; omega, ?_⟩
      · dsimp only
        refine (bind_okS (a := false) (s' := s) ?_).trans ?_
        · rw [bind_okS (hMteS s hs.1)]; rfl
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine (bind_okS hw).trans ?_
        simp only [hF2, Bool.false_eq_true, ↓reduceIte]
        rfl
      · show BitVec.addInt md'.paddress.address 1 = md.paddress.address + BitVec.ofNat 56 (i + 1).toNat
        rw [haddr, show (i + 1).toNat = i.toNat + 1 by omega, BitVec.ofNat_add]
        show md.paddress.address + BitVec.ofNat 56 i.toNat + BitVec.ofInt 56 1 = _
        rw [BitVec.add_assoc]
        first | rfl | decide | simp
    · intro i b s hP
      simp only [pure_bind]
      exact hP.1
  · obtain ⟨shape, data⟩ := hfault hF
    have hD : IsDebugException md.fault t3 = .ok (md.fault.statuscode == Fault.Fault_Debug) t3 := by
      have hne : (md.fault.statuscode != Fault.Fault_None) = true := hF
      unfold IsDebugException
      simp only [ArmFull.assert, PreSail.assert, hne, ↓reduceIte, pure_bind]
      rfl
    cases hdb : (md.fault.statuscode == Fault.Fault_Debug)
    · obtain ⟨final, hab', hdone⟩ := dcAbort_takenRegs hu2 regval md.fault shape data hregs
      refine runOK2_bind_err (e := .User (.Error_ExceptionTaken ())) (s' := final) ?_ ?_
      · rw [bind_okS hD]; simp only [hdb, Bool.false_eq_true, ↓reduceIte]; exact hab'
      · exact (runOK2_user (.Error_ExceptionTaken ()) final).2
          ⟨by simp [AllowedExc, IsExceptionTaken], by simpa [IsExceptionTaken] using hdone⟩
    · obtain ⟨final, hab', hdone⟩ :=
        dcAbort_takenRegs hu2 (Align_bits regval ↑(zvaSize t1.regs)) md.fault shape data hregs
      refine runOK2_bind_err (e := .User (.Error_ExceptionTaken ())) (s' := final) ?_ ?_
      · rw [bind_okS hD]; simp only [hdb, ↓reduceIte]; exact hab'
      · exact (runOK2_user (.Error_ExceptionTaken ()) final).2
          ⟨by simp [AllowedExc, IsExceptionTaken], by simpa [IsExceptionTaken] using hdone⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- `memZero_runOK2` in the census shape. -/
theorem memZero_runOK2P (hB : DataMemoryBacked sX)
    (hM : Mem.Store.MemPremises sX) (hZB : ∀ u, ExecInvW W sX u → ZeroBlockWellFormed u.regs)
    (hT : DcZeroTranslateContractP W sX) (hS : ZvaStoreFrame W sX) (regval : BitVec 64) (u : State)
    (hu : ExecInvP W sX u) :
    RunOK2 (ExecInvP W sX) (fun v => projRegs v = projRegs sX) (TakenRegs sX)
      (AArch64_MemZero regval .CacheType_Data u) := by
  have uc := SysOpsW.userCtx_of_strong hu.1.1.1
  have hTme : featureAt u.regs .FEAT_TME = false := hu.1.1.1.2.1.1.2.1
  have hMte : featureAt u.regs .FEAT_MTE2 = false := (execInvW_featureAt_eq hu.1 _).trans hM.noMTE2
  obtain ⟨acc, t1, hacc, hr1, hm1, ht1⟩ := Mem.createAccDescDCZero_same false true u uc.el0 uc.noAArch32Above
    uc.aa64el0 uc.securityEncoding uc.aarch64 hTme
  have hu1 : ExecInvP W sX t1 := execInvP_of_regs hu (execInvW_same hr1 hm1 ht1 hu.1) hr1
  have hzb := hZB u hu.1
  have hsz : zvaSize u.regs =
      Int.toNatChecked (4 * 2 ^ ((_get_DCZID_EL0_Type_BS (Register.DCZID_EL0.get u.regs)).toNat : Int)) := rfl
  have hA : (zvaSize u.regs ≤b MAX_ZERO_BLOCK_SIZE) = true := by
    have h1 := hzb.1
    rw [zvaSize_eq]
    simp only [decide_eq_true_eq, ge_iff_le]
    first | exact decide_eq_true h1 | exact Nat.ble_eq.2 h1 | simpa using h1
  unfold AArch64_MemZero
  rw [bind_okS (x := (readReg Register.DCZID_EL0 : SailM (BitVec 64))) (s' := u)
    (a := Register.DCZID_EL0.get u.regs) rfl]
  dsimp only
  rw [← hsz]
  simp only [hA, ArmFull.assert, PreSail.assert, ↓reduceIte, pure_bind]
  rw [bind_okS (show HaveMTE2Ext () u = .ok false u by rw [HaveMTE2Ext, feature_run, hMte])]
  simp only [Bool.false_eq_true, ↓reduceIte,
    show (CacheType.CacheType_Data == CacheType.CacheType_Tag ||
      CacheType.CacheType_Data == CacheType.CacheType_Data_Tag) = false from rfl,
    show (CacheType.CacheType_Data == CacheType.CacheType_Data) = true from rfl]
  rw [bind_okS hacc]
  simp only [Bool.true_or, ↓reduceIte]
  have e : zvaSize t1.regs = zvaSize u.regs := by rw [hr1]
  rw [← e]
  exact dataMemZero_runOK2P hB hM hT hS regval acc t1 hu1 ⟨u, t1, hr1.symm, hacc⟩

end

end IsaWitness.Std.Cycle.Proof.DcVa
