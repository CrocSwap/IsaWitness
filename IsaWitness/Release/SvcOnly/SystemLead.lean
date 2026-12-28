/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.S3DcVa
public import IsaWitness.ModelIface.Arch.Interface.S3El3Traps
public import IsaWitness.ModelIface.Arch.Interface.S3TakeExcSveSme
public import IsaWitness.ModelIface.Step.Export.UserTrapLeads
public import IsaWitness.ModelIface.Step.Export.InstructionData.Shims

@[expose] public section
/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/

 noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Iesb IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.ModelIface.Step.S3DcVa
open IsaWitness.ModelIface.Step.SysReg.WrapRead

namespace IsaWitness.Release.Export.SvcOnly
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable [IsaWitness.ModelIface.Step.StepFacts]

private def excKindOfEc (ec : Int) : ArmFull.Exception :=
  if ec = 0 then .Exception_Uncategorized
  else if ec = 7 then .Exception_AdvSIMDFPAccessTrap
  else if ec = 24 then .Exception_SystemRegisterTrap
  else if ec = 25 then .Exception_SVEAccessTrap
  else .Exception_SMEAccessTrap

private theorem condSyndrome_ok (s : State) (hnrw : s.regs.PSTATE.nRW = 0#1)
    (haa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    ∃ v t, ConditionSyndrome () s = .ok v t ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags ∧ t.events = s.events := by
  let t1 := bumpState 725 s
  let t2 := bumpState 726 t1
  obtain ⟨v1, h1⟩ : ∃ v, undefined_bitvector_at (nextLabel 725 s) 4 t1 = .ok v t1 := ⟨_, rfl⟩
  obtain ⟨v2, h2⟩ : ∃ v, undefined_bitvector_at (nextLabel 726 t1) 5 t2 = .ok v t2 := ⟨_, rfl⟩
  have hU32 : UsingAArch32 () t2 = .ok false t2 :=
    IsaWitness.Std.usingAArch32_run t2 hnrw haa64
  have hC : ∃ v, ConditionSyndrome () s = .ok v t2 := by
    unfold ConditionSyndrome
    simp only [Bind.bind, EStateM.bind, pure, EStateM.pure, occLabel_run,
      show bumpState 725 s = t1 from rfl, h1, show bumpState 726 t1 = t2 from rfl, h2,
      hU32, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl⟩
  obtain ⟨v, hC⟩ := hC
  exact ⟨v, t2, hC, rfl, rfl, rfl, rfl⟩

private theorem trapSyndrome_pavalid (w : BitVec 32) (ec : Int) (s : State)
    (hec : ec = 0 ∨ ec = 7 ∨ ec = 24 ∨ ec = 25 ∨ ec = 29)
    (hnrw : s.regs.PSTATE.nRW = 0#1) (haa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    ∃ rec t, AArch64_SystemAccessTrapSyndrome w ec s = .ok rec t ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags ∧ t.events = s.events ∧
      rec.exceptype = excKindOfEc ec ∧ rec.pavalid = false := by
  rcases hec with rfl | rfl | rfl | rfl | rfl
  · unfold AArch64_SystemAccessTrapSyndrome ExceptionSyndrome excKindOfEc
    exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · let s1 := bumpState 2414 s
    obtain ⟨e0, he0⟩ : ∃ e, undefined_ExceptionRecord (nextLabel 2414 s) () s1 = .ok e s1 :=
      ⟨_, rfl⟩
    have hEx : ∃ rec0 s2, ExceptionSyndrome .Exception_AdvSIMDFPAccessTrap s1 = .ok rec0 s2 ∧
        s2.regs = s1.regs ∧ s2.mem = s1.mem ∧ s2.tags = s1.tags ∧ s2.events = s1.events ∧
        rec0.exceptype = .Exception_AdvSIMDFPAccessTrap ∧ rec0.pavalid = false := by
      unfold ExceptionSyndrome; exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨rec0, s2, hExRun, hr2, hm2, ht2, he2, hty0, hpa0⟩ := hEx
    obtain ⟨vCond, t2, hCond, hrc, hmc, htc, hec'⟩ :=
      condSyndrome_ok s2 (by rw [hr2]; exact hnrw) (by unfold featureAt; rw [hr2]; exact haa64)
    have hSyn : AArch64_SystemAccessTrapSyndrome w 7 s =
        .ok { rec0 with syndrome := Sail.BitVec.updateSubrange rec0.syndrome 24 20 vCond } t2 := by
      unfold AArch64_SystemAccessTrapSyndrome
      simp only [Bind.bind, EStateM.bind, pure, EStateM.pure, occLabel_run,
        show bumpState 2414 s = s1 from rfl, he0]
      change (ExceptionSyndrome .Exception_AdvSIMDFPAccessTrap >>= fun w__1 =>
        ConditionSyndrome () >>= fun w__2 =>
          pure { w__1 with syndrome := Sail.BitVec.updateSubrange w__1.syndrome 24 20 w__2 }) s1 = _
      simp only [Bind.bind, EStateM.bind, pure, EStateM.pure, hExRun, hCond]
    exact ⟨_, t2, hSyn, hrc.trans hr2, hmc.trans hm2, htc.trans ht2, hec'.trans he2, hty0, hpa0⟩
  · unfold AArch64_SystemAccessTrapSyndrome ExceptionSyndrome excKindOfEc
    exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · unfold AArch64_SystemAccessTrapSyndrome ExceptionSyndrome excKindOfEc
    exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · unfold AArch64_SystemAccessTrapSyndrome ExceptionSyndrome excKindOfEc
    exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem trap_lead_pa (target : BitVec 2) (ec : Int) (s : State)
    (hec : ec = 0 ∨ ec = 7 ∨ ec = 24 ∨ ec = 25 ∨ ec = 29)
    (el0 : s.regs.PSTATE.EL = EL0) (hnrw : s.regs.PSTATE.nRW = 0#1)
    (haa64 : featureAt s.regs .FEAT_AA64EL0 = true) (upper : target ≠ EL0)
    (available : Regime.haveEL s.regs target = true) :
    Lead (AArch64_SystemAccessTrap target ec) s (fun next => ∃ record,
      record.exceptype = excKindOfEc ec ∧
      record.pavalid = false ∧
      next = AArch64_TakeException target record s.regs._PC 0) := by
  have gate : (do
    if ((← do (pure ((← do (HaveEL target)) && ((target != EL0) : Bool)))) : Bool)
    then do
      let p ← readReg Register.PSTATE
      pure (BitVec.toNat target ≥b BitVec.toNat p.EL)
    else pure false : SailM Bool) s = .ok true s := by
    have level := Regime.haveEL_run target s
    rw [available] at level
    have nonzero : (target != EL0) = true := by simpa using upper
    have lower : (BitVec.toNat target ≥b BitVec.toNat EL0) = true := by
      change decide (target.toNat ≥ 0) = true; simp
    simp only [bind, EStateM.bind, pure, EStateM.pure, level, nonzero,
      Bool.and_self, ↓reduceIte, PreSail.readReg_apply, pstate_get, el0, lower]
  unfold AArch64_SystemAccessTrap
  refine lead_bindv ⟨s, gate, rfl, rfl, rfl, rfl⟩ fun t same => ?_
  have passed : ArmFull.assert true "sail-inputs/03-v8_base.sail:33923.86-33923.87" t =
      .ok () t := rfl
  refine lr_keep same ⟨t, passed, rfl, rfl, rfl, rfl⟩ fun u stable => ?_
  have hpc : ThisInstrAddr 64 u = .ok s.regs._PC u := by
    unfold ThisInstrAddr
    have hass : ArmFull.assert true "sail-inputs/03-v8_base.sail:7754.45-7754.46" u =
        .ok () u := rfl
    simp only [show (64 == 64) = true from rfl, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure,
      PreSail.readReg_apply, hass]
    have hpc0 : BitVec.castWidth (Sail.BitVec.extractLsb (Register._PC.get u.regs)
        (Int.toNatChecked (↑(64 : Nat) - 1)) 0) = s.regs._PC := by
      have hr : Register._PC.get u.regs = s.regs._PC := by rw [stable.1]; rfl
      rw [hr]
      change BitVec.castWidth (BitVec.extractLsb 63 0 s.regs._PC) = s.regs._PC
      ext i hi; simp [BitVec.castWidth, BitVec.getLsbD_eq_getElem hi]
    rw [hpc0]
  refine lr_keep stable ⟨u, hpc, rfl, rfl, rfl, rfl⟩ fun v stable2 => ?_
  have hti : ThisInstr () v = .ok (Register.«__ThisInstr».get s.regs) v := by
    unfold ThisInstr; simp only [PreSail.readReg_apply, Register.«__ThisInstr», stable2.1]
  refine lr_keep stable2 ⟨v, hti, rfl, rfl, rfl, rfl⟩ fun w stable3 => ?_
  obtain ⟨record, mid, hsyn, hmr, hmm, hmt, hme, hty, hpa⟩ :=
    trapSyndrome_pavalid (Register.«__ThisInstr».get s.regs) ec w hec
      (by rw [stable3.1]; exact hnrw) (by unfold featureAt; rw [stable3.1]; exact haa64)
  refine lr_keep stable3 ⟨mid, hsyn, hmr, hmm, hmt, hme⟩ fun x stable4 => ?_
  exact ⟨AArch64_TakeException target record s.regs._PC 0, x,
    ⟨record, hty, hpa, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩


theorem systemLead (target : BitVec 2) (ec : Int) (s : State)
    (hec : ec = 0 ∨ ec = 7 ∨ ec = 24 ∨ ec = 25 ∨ ec = 29)
    (ready : CycleExecReady s) (upper : target ≠ EL0)
    (available : Regime.haveEL s.regs target = true) :
    ∃ mid rec, Drive.Same s mid ∧ rec.pavalid = false ∧
      EntryLivenessKindExt rec.exceptype ∧
      rec.exceptype ≠ .Exception_SupervisorCall ∧ rec.exceptype ≠ .Exception_IRQ ∧
      rec.exceptype ≠ .Exception_FIQ ∧
      AArch64_SystemAccessTrap target ec s =
        AArch64_TakeException target rec s.regs._PC 0 mid := by
  have user := ready.1.user
  obtain ⟨next, mid, ⟨rec, ty, pa, eq⟩, same, run⟩ :=
    trap_lead_pa target ec s hec user.el0 user.aarch64 user.aa64el0 upper available
  refine ⟨mid, rec, same, pa, ?_, ?_, ?_, ?_, by rw [run, eq]⟩
  · rw [ty]
    rcases hec with rfl | rfl | rfl | rfl | rfl
    · exact .inl (by rw [entryLivenessKind_iff]; simp [excKindOfEc])
    · exact .inl (by rw [entryLivenessKind_iff]; simp [excKindOfEc])
    · exact .inl (by rw [entryLivenessKind_iff]; simp [excKindOfEc])
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
  all_goals
    rw [ty]
    rcases hec with rfl | rfl | rfl | rfl | rfl <;> intro e <;> cases e

end IsaWitness.Release.Export.SvcOnly
