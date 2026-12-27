/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT.FpGate
import IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT.FpcrImpA
import IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT.FpcrImpB
import IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT.FpcrImpC

@[expose] public noncomputable section
/-!
# S3 UserSysCallsT: FP `UserSysReg` Reads and Writes (`FPCR`/`FPSR`) (D1059)
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
open IsaWitness.Std.SysTable
open IsaWitness.ModelIface.Step.S3DcVa
open IsaWitness.ModelIface.Step.S3TimedWait

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 20000

namespace IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT

/-! ## `__get_FPCR` / `__set_FPCR` helpers -/

namespace FpSteps

theorem bind_currentELTail_stepOK [IsaWitness.ModelIface.Step.StepFacts]
    {sX u : State} {Iw E : State → Prop}
    (op0 op1 n m op2 : Int) (t : BitVec 5) (body : SailM Unit)
    (hBody : StepOK (ExecW sX) Iw E (body u)) :
    StepOK (ExecW sX) Iw E
      ((body >>= fun _ => SailME.run (currentELTail op0 op1 n m op2 t)) u) := by
  cases hR : body u with
  | ok a v =>
    rw [hR] at hBody
    have hel0 : v.regs.PSTATE.EL = EL0 := hBody.1.1.user.el0
    simp only [Bind.bind, EStateM.bind, hR,
      IsaWitness.Std.SysTable.currentELTail_el0 op0 op1 n m op2 t v hel0]
    exact hBody
  | error e v =>
    rw [hR] at hBody
    simp only [Bind.bind, EStateM.bind, hR]
    exact hBody

theorem get_fpcr_ok (v : BitVec 64) (s : State) :
    ∃ w, __get_FPCR v s = .ok w s := by
  unfold __get_FPCR
  obtain ⟨b, answer⟩ := fpRaz
  cases b <;>
    (simp only [answer, fpInv, fpDz, fpOvf, fpUnd, fpIx, fpId, pure_bind,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure]
     exact ⟨_, rfl⟩)

theorem write_fpcr_k [IsaWitness.ModelIface.Step.StepFacts]
    {sX u : State} (f : BitVec 64 → BitVec 64) (k : Unit → SailM Unit) (hI : ExecW sX u)
    (hk : ∀ u', ExecW sX u' → ∃ u2, k () u' = .ok () u2 ∧ ExecW sX u2) :
    ∃ u2, (readReg Register.FPCR >>= fun w => writeReg Register.FPCR (f w) >>= k) u = .ok () u2 ∧
      ExecW sX u2 := by
  obtain ⟨u2, h2, hI2⟩ := hk
    { u with regs := Register.FPCR.set (f (Register.FPCR.get u.regs)) u.regs }
    (execW_set_fpcr _ hI)
  refine ⟨u2, ?_, hI2⟩
  simp only [Bind.bind, EStateM.bind, PreSail.readReg_apply, PreSail.writeReg_apply, h2]

theorem write_fpcr_last [IsaWitness.ModelIface.Step.StepFacts]
    {sX u : State} (f : BitVec 64 → BitVec 64) (hI : ExecW sX u) :
    ∃ u', (readReg Register.FPCR >>= fun w => writeReg Register.FPCR (f w)) u = .ok () u' ∧
      ExecW sX u' := by
  refine ⟨{ u with regs := Register.FPCR.set (f (Register.FPCR.get u.regs)) u.regs }, ?_,
    execW_set_fpcr _ hI⟩
  simp only [Bind.bind, EStateM.bind, PreSail.readReg_apply, PreSail.writeReg_apply]

theorem set_fpcr_execW [IsaWitness.ModelIface.Step.StepFacts]
    {sX u : State} (v : BitVec 64) (hI : ExecW sX u) :
    ∃ u', __set_FPCR v u = .ok () u' ∧ ExecW sX u' := by
  unfold __set_FPCR
  obtain ⟨b, answer⟩ := fpRaz
  cases b
  · simp only [answer, fpInv, fpDz, fpOvf, fpUnd, fpIx, fpId, pure_bind,
      Bool.not_true, Bool.not_false, ↓reduceIte, bind_assoc]
    refine write_fpcr_k _ _ hI fun _ h1 => ?_
    refine write_fpcr_k _ _ h1 fun _ h2 => ?_
    refine write_fpcr_k _ _ h2 fun _ h3 => ?_
    refine write_fpcr_k _ _ h3 fun _ h4 => ?_
    refine write_fpcr_k _ _ h4 fun _ h5 => ?_
    refine write_fpcr_k _ _ h5 fun _ h6 => ?_
    refine write_fpcr_k _ _ h6 fun _ h7 => ?_
    refine write_fpcr_k _ _ h7 fun _ h8 => ?_
    refine write_fpcr_k _ _ h8 fun _ h9 => ?_
    refine write_fpcr_k _ _ h9 fun _ h10 => ?_
    refine write_fpcr_k _ _ h10 fun _ h11 => ?_
    exact write_fpcr_last _ h11
  · simp only [answer, fpInv, fpDz, fpOvf, fpUnd, fpIx, fpId, pure_bind,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, bind_assoc]
    refine write_fpcr_k _ _ hI fun _ h1 => ?_
    refine write_fpcr_k _ _ h1 fun _ h2 => ?_
    refine write_fpcr_k _ _ h2 fun _ h3 => ?_
    refine write_fpcr_k _ _ h3 fun _ h4 => ?_
    refine write_fpcr_k _ _ h4 fun _ h5 => ?_
    refine write_fpcr_k _ _ h5 fun _ h6 => ?_
    refine write_fpcr_k _ _ h6 fun _ h7 => ?_
    refine write_fpcr_k _ _ h7 fun _ h8 => ?_
    refine write_fpcr_k _ _ h8 fun _ h9 => ?_
    exact write_fpcr_last _ h9

/-! ## 4 FP Operations: `FPCR` / `FPSR` read and write -/

theorem userSysRead_fpcr_step [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {Iw E : State → Prop}
    (hTrap07 : Trap07OK W sX E) (hEl3 : FpEl3OK W sX E)
    (hI : ExecInvW W sX u) (t : BitVec 5) :
    StepOK (ExecW sX) Iw E ((Call.userSys (.read .fpcr t)).run u) := by
  have hNoTme : featureAt u.regs .FEAT_TME = false := hI.1.1.2.1.1.2.1
  have hChk := IsaWitness.Std.SysTable.checkSystemAccess_off 3#2 3#3 4#4 4#4 0#3 t 1#1 u hNoTme
  change StepOK (ExecW sX) Iw E
    ((AArch64_CheckSystemAccess 3#2 3#3 4#4 4#4 0#3 t 1#1 >>= fun _ =>
      AArch64_SysRegRead 3 3 4 4 0 t.toNat) u)
  simp only [Bind.bind, EStateM.bind, hChk]
  rw [IsaWitness.Std.SysTable.Wrappers.fpcr_read t, IsaWitness.Std.SysTable.rawRead_run]
  let v := skipState [2895, 2896] u
  have hIv : ExecInvW W sX v := execInvW_of_same hI (skipState_same _ u).1
    (skipState_same _ u).2.1 (skipState_same _ u).2.2.1
  have hel0 : u.regs.PSTATE.EL = EL0 := hI.1.1.1.1.user.el0
  have hel0v : v.regs.PSTATE.EL = EL0 := hIv.1.1.1.1.user.el0
  rw [hel0]
  refine bind_currentELTail_stepOK 3 3 4 4 0 t _ ?_
  change StepOK (ExecW sX) Iw E
    (FPCR_SysRegRead_48b824e8174adfc0 EL0 3#2 3#3 4#4 0#3 4#4 t.toNat v)
  rw [IsaWitness.Std.SysTable.fpcrRead_gate EL0 t v hel0v]
  refine fpGateRaw_stepOK hTrap07 hEl3 hIv _ fun w hIw => ?_
  simp only [Bind.bind, EStateM.bind, PreSail.readReg_apply]
  obtain ⟨fv, hGet⟩ := get_fpcr_ok (Register.FPCR.get w.regs) w
  simp only [hGet]
  obtain ⟨w', hSet, hIw'⟩ := x_set64_execW t fv hIw.1.1
  rw [hSet]; exact hIw'

theorem userSysRead_fpsr_step [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {Iw E : State → Prop}
    (hTrap07 : Trap07OK W sX E) (hEl3 : FpEl3OK W sX E)
    (hI : ExecInvW W sX u) (t : BitVec 5) :
    StepOK (ExecW sX) Iw E ((Call.userSys (.read .fpsr t)).run u) := by
  have hNoTme : featureAt u.regs .FEAT_TME = false := hI.1.1.2.1.1.2.1
  have hChk := IsaWitness.Std.SysTable.checkSystemAccess_off 3#2 3#3 4#4 4#4 1#3 t 1#1 u hNoTme
  change StepOK (ExecW sX) Iw E
    ((AArch64_CheckSystemAccess 3#2 3#3 4#4 4#4 1#3 t 1#1 >>= fun _ =>
      AArch64_SysRegRead 3 3 4 4 1 t.toNat) u)
  simp only [Bind.bind, EStateM.bind, hChk]
  rw [IsaWitness.Std.SysTable.Wrappers.fpsr_read t, IsaWitness.Std.SysTable.rawRead_run]
  let v := skipState [2895, 2896] u
  have hIv : ExecInvW W sX v := execInvW_of_same hI (skipState_same _ u).1
    (skipState_same _ u).2.1 (skipState_same _ u).2.2.1
  have hel0 : u.regs.PSTATE.EL = EL0 := hI.1.1.1.1.user.el0
  have hel0v : v.regs.PSTATE.EL = EL0 := hIv.1.1.1.1.user.el0
  rw [hel0]
  refine bind_currentELTail_stepOK 3 3 4 4 1 t _ ?_
  change StepOK (ExecW sX) Iw E
    (FPSR_SysRegRead_f0c8f9b942affbc0 EL0 3#2 3#3 4#4 1#3 4#4 t.toNat v)
  rw [IsaWitness.Std.SysTable.fpsrRead_gate EL0 t v hel0v]
  refine fpGateRaw_stepOK hTrap07 hEl3 hIv _ fun w hIw => ?_
  simp only [Bind.bind, EStateM.bind, PreSail.readReg_apply]
  obtain ⟨w', hSet, hIw'⟩ := x_set64_execW t _ hIw.1.1
  rw [hSet]; exact hIw'

theorem userSysWrite_fpcr_step [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {Iw E : State → Prop}
    (hTrap07 : Trap07OK W sX E) (hEl3 : FpEl3OK W sX E)
    (hI : ExecInvW W sX u) (t : BitVec 5) :
    StepOK (ExecW sX) Iw E ((Call.userSys (.write .fpcr t)).run u) := by
  have hNoTme : featureAt u.regs .FEAT_TME = false := hI.1.1.2.1.1.2.1
  have hChk := IsaWitness.Std.SysTable.checkSystemAccess_off 3#2 3#3 4#4 4#4 0#3 t 0#1 u hNoTme
  change StepOK (ExecW sX) Iw E
    ((AArch64_CheckSystemAccess 3#2 3#3 4#4 4#4 0#3 t 0#1 >>= fun _ =>
      AArch64_SysRegWrite 3 3 4 4 0 t.toNat) u)
  simp only [Bind.bind, EStateM.bind, hChk]
  rw [IsaWitness.Std.SysTable.Wrappers.fpcr_write t]
  have hUserB : Debug.UserCtx (bumpState 2897 u) :=
    (execInvW_of_same (v := bumpState 2897 u) hI rfl rfl rfl).1.1.1.1.user
  obtain ⟨mask, hMask⟩ := IsaWitness.Std.SysTable.pmuMask_run (bumpState 2897 u)
    hUserB.el0 hUserB.aarch64 hUserB.noAArch32Above hUserB.aa64el0 hUserB.pmuCounters
  rw [IsaWitness.Std.SysTable.rawWrite_run t _ u _ mask hMask]
  let v := skipState ([2897] ++ SysTable.pmuMaskSites (bumpState 2897 u).regs ++ [2898, 2899]) u
  have hIv : ExecInvW W sX v := execInvW_of_same hI (skipState_same _ u).1
    (skipState_same _ u).2.1 (skipState_same _ u).2.2.1
  have hel0 : u.regs.PSTATE.EL = EL0 := hI.1.1.1.1.user.el0
  have hel0v : v.regs.PSTATE.EL = EL0 := hIv.1.1.1.1.user.el0
  rw [hel0]
  change StepOK (ExecW sX) Iw E
    (FPCR_SysRegWrite_b4b7f4f4f63e39e4 EL0 3#2 3#3 4#4 0#3 4#4 t.toNat v)
  rw [IsaWitness.Std.SysTable.fpcrWrite_gate EL0 t v hel0v]
  refine fpGateRaw_stepOK hTrap07 hEl3 hIv _ fun w hIw => ?_
  simp only [Bind.bind, EStateM.bind, IsaWitness.Std.Regs.x_read64_total_spec t.toNat w t.isLt]
  obtain ⟨w', hSet, hIw'⟩ := set_fpcr_execW _ hIw.1.1
  rw [hSet]; exact hIw'

theorem userSysWrite_fpsr_step [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {Iw E : State → Prop}
    (hTrap07 : Trap07OK W sX E) (hEl3 : FpEl3OK W sX E)
    (hI : ExecInvW W sX u) (t : BitVec 5) :
    StepOK (ExecW sX) Iw E ((Call.userSys (.write .fpsr t)).run u) := by
  have hNoTme : featureAt u.regs .FEAT_TME = false := hI.1.1.2.1.1.2.1
  have hChk := IsaWitness.Std.SysTable.checkSystemAccess_off 3#2 3#3 4#4 4#4 1#3 t 0#1 u hNoTme
  change StepOK (ExecW sX) Iw E
    ((AArch64_CheckSystemAccess 3#2 3#3 4#4 4#4 1#3 t 0#1 >>= fun _ =>
      AArch64_SysRegWrite 3 3 4 4 1 t.toNat) u)
  simp only [Bind.bind, EStateM.bind, hChk]
  rw [IsaWitness.Std.SysTable.Wrappers.fpsr_write t]
  have hUserB : Debug.UserCtx (bumpState 2897 u) :=
    (execInvW_of_same (v := bumpState 2897 u) hI rfl rfl rfl).1.1.1.1.user
  obtain ⟨mask, hMask⟩ := IsaWitness.Std.SysTable.pmuMask_run (bumpState 2897 u)
    hUserB.el0 hUserB.aarch64 hUserB.noAArch32Above hUserB.aa64el0 hUserB.pmuCounters
  rw [IsaWitness.Std.SysTable.rawWrite_run t _ u _ mask hMask]
  let v := skipState ([2897] ++ SysTable.pmuMaskSites (bumpState 2897 u).regs ++ [2898, 2899]) u
  have hIv : ExecInvW W sX v := execInvW_of_same hI (skipState_same _ u).1
    (skipState_same _ u).2.1 (skipState_same _ u).2.2.1
  have hel0 : u.regs.PSTATE.EL = EL0 := hI.1.1.1.1.user.el0
  have hel0v : v.regs.PSTATE.EL = EL0 := hIv.1.1.1.1.user.el0
  rw [hel0]
  change StepOK (ExecW sX) Iw E
    (FPSR_SysRegWrite_d0a803d1b7d0c76d EL0 3#2 3#3 4#4 1#3 4#4 t.toNat v)
  rw [IsaWitness.Std.SysTable.fpsrWrite_gate EL0 t v hel0v]
  refine fpGateRaw_stepOK hTrap07 hEl3 hIv _ fun w hIw => ?_
  simp only [Bind.bind, EStateM.bind, IsaWitness.Std.Regs.x_read64_total_spec t.toNat w t.isLt,
    PreSail.writeReg_apply]
  exact execW_set_fpsr _ hIw.1.1

end FpSteps

private theorem get_fpcr_ok (v : BitVec 64) (s : State) :
    ∃ w, __get_FPCR v s = .ok w s := by
  exact FpSteps.get_fpcr_ok v s

private theorem write_fpcr_k [IsaWitness.ModelIface.Step.StepFacts]
    {sX u : State} (f : BitVec 64 → BitVec 64) (k : Unit → SailM Unit) (hI : ExecW sX u)
    (hk : ∀ u', ExecW sX u' → ∃ u2, k () u' = .ok () u2 ∧ ExecW sX u2) :
    ∃ u2, (readReg Register.FPCR >>= fun w => writeReg Register.FPCR (f w) >>= k) u = .ok () u2 ∧
      ExecW sX u2 := by
  exact FpSteps.write_fpcr_k f k hI hk

private theorem write_fpcr_last [IsaWitness.ModelIface.Step.StepFacts]
    {sX u : State} (f : BitVec 64 → BitVec 64) (hI : ExecW sX u) :
    ∃ u', (readReg Register.FPCR >>= fun w => writeReg Register.FPCR (f w)) u = .ok () u' ∧
      ExecW sX u' := by
  exact FpSteps.write_fpcr_last f hI

private theorem set_fpcr_execW [IsaWitness.ModelIface.Step.StepFacts]
    {sX u : State} (v : BitVec 64) (hI : ExecW sX u) :
    ∃ u', __set_FPCR v u = .ok () u' ∧ ExecW sX u' := by
  exact FpSteps.set_fpcr_execW v hI

theorem userSysRead_fpcr_step [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {E : State → Prop}
    (hTrap07 : Trap07OK W sX E) (hEl3 : FpEl3OK W sX E)
    (hI : ExecInvW W sX u) (t : BitVec 5) :
    StepOK (ExecW sX) (ExecW sX) E ((Call.userSys (.read .fpcr t)).run u) := by
  exact FpSteps.userSysRead_fpcr_step hTrap07 hEl3 hI t

theorem userSysRead_fpsr_step [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {E : State → Prop}
    (hTrap07 : Trap07OK W sX E) (hEl3 : FpEl3OK W sX E)
    (hI : ExecInvW W sX u) (t : BitVec 5) :
    StepOK (ExecW sX) (ExecW sX) E ((Call.userSys (.read .fpsr t)).run u) := by
  exact FpSteps.userSysRead_fpsr_step hTrap07 hEl3 hI t

theorem userSysWrite_fpcr_step [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {E : State → Prop}
    (hTrap07 : Trap07OK W sX E) (hEl3 : FpEl3OK W sX E)
    (hI : ExecInvW W sX u) (t : BitVec 5) :
    StepOK (ExecW sX) (ExecW sX) E ((Call.userSys (.write .fpcr t)).run u) := by
  exact FpSteps.userSysWrite_fpcr_step hTrap07 hEl3 hI t

theorem userSysWrite_fpsr_step [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {E : State → Prop}
    (hTrap07 : Trap07OK W sX E) (hEl3 : FpEl3OK W sX E)
    (hI : ExecInvW W sX u) (t : BitVec 5) :
    StepOK (ExecW sX) (ExecW sX) E ((Call.userSys (.write .fpsr t)).run u) := by
  exact FpSteps.userSysWrite_fpsr_step hTrap07 hEl3 hI t

end IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT
