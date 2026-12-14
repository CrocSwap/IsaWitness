/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.SystemTrapEntry

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Drive IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 1500000


private theorem scalarSystemSyndrome_keeps (word : BitVec 32) (ec : Int) (s : State)
    (a64 : s.regs.PSTATE.nRW = 0#1) (aa64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (supported : ec = 0 ∨ ec = 7 ∨ ec = 24) :
    ∃ record, Keeps (AArch64_SystemAccessTrapSyndrome word ec) s record ∧
      (record.exceptype = .Exception_Uncategorized ∨ record.exceptype =
        .Exception_AdvSIMDFPAccessTrap ∨
        record.exceptype = .Exception_SystemRegisterTrap) ∧ record.pavalid = false := by
  rcases supported with rfl | rfl | rfl
  · exact ⟨_, ⟨_, rfl, rfl, rfl, rfl, rfl⟩, Or.inl rfl, rfl⟩
  · let t := bumpState 2414 s
    let after := bumpState 6 (bumpState 137 (bumpState 721 t))
    let c := bumpState 725 after
    let final := bumpState 726 c
    obtain ⟨discarded, draw⟩ : ∃ v,
        (do let l ← ArmFull.occLabel 2414; undefined_ExceptionRecord l () : SailM ExceptionRecord)
          s =
        .ok v t := ⟨_, rfl⟩
    obtain ⟨report, made, kind, noPa⟩ : ∃ r, ExceptionSyndrome .Exception_AdvSIMDFPAccessTrap t =
      .ok r after ∧
        r.exceptype = .Exception_AdvSIMDFPAccessTrap ∧ r.pavalid = false := ⟨_, rfl, rfl, rfl⟩
    obtain ⟨cv, cond⟩ : ∃ v, undefined_bitvector_at (nextLabel 725 after) 4 c = .ok v c := ⟨_, rfl⟩
    obtain ⟨sv, synd⟩ : ∃ v, undefined_bitvector_at (nextLabel 726 c) 5 final = .ok v final := ⟨_,
      rfl⟩
    let value := Sail.BitVec.updateSubrange (BitVec.update sv 4 (Bit 1#1)) 3 0 0b1110#4
    let actual := { report with syndrome := Sail.BitVec.updateSubrange report.syndrome 24 20 value }
    have state64 := usingAArch32_run final
      (show final.regs.PSTATE.nRW = 0#1 from a64) (show featureAt final.regs .FEAT_AA64EL0 = true
        from aa64)
    have condition : ConditionSyndrome () after = .ok value final := by
      simp only [ConditionSyndrome, Bind.bind, EStateM.bind, occLabel_run, cond, synd, state64,
        Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure, value, c, final]
    refine ⟨actual, ⟨final, ?_, rfl, rfl, rfl, rfl⟩, Or.inr (Or.inl kind), noPa⟩
    unfold AArch64_SystemAccessTrapSyndrome
    simp only [Regime.bind_okS draw, Regime.bind_okS made, Regime.bind_okS condition, actual]
    rfl
  · obtain ⟨report, kept, kind, noPa⟩ := step_trapSyndrome_keeps word s
    exact ⟨report, kept, Or.inr (Or.inr kind), noPa⟩

/-- System-register and FP-access rows can report classes 0, 7, and 24.
The handoff uses the actual syndrome and live faulting PC. -/
theorem systemTrapClasses_handoff (target : BitVec 2) (ec : Int) (s : State)
    (el0 : s.regs.PSTATE.EL = EL0) (upper : target ≠ EL0)
    (available : haveEL s.regs target = true) (a64 : s.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt s.regs .FEAT_AA64EL0 = true) (supported : ec = 0 ∨ ec = 7 ∨ ec = 24) :
    Lead (AArch64_SystemAccessTrap target ec) s (fun next => ∃ record,
      (record.exceptype = .Exception_Uncategorized ∨ record.exceptype =
        .Exception_AdvSIMDFPAccessTrap ∨
        record.exceptype = .Exception_SystemRegisterTrap) ∧ record.pavalid = false ∧
      next = AArch64_TakeException target record s.regs._PC 0) := by
  have gate : (do
    if ((← do (pure ((← do (HaveEL target)) && ((target != EL0) : Bool)))) : Bool)
    then do
      let p ← readReg Register.PSTATE
      pure (BitVec.toNat target ≥b BitVec.toNat p.EL)
    else pure false : SailM Bool) s = .ok true s := by
    have level := IsaWitness.Std.Regime.haveEL_run target s
    rw [available] at level
    have nonzero : (target != EL0) = true := by simpa using upper
    have lower : (BitVec.toNat target ≥b BitVec.toNat EL0) = true := by
      change decide (target.toNat ≥ 0) = true
      simp
    simp only [bind, EStateM.bind, pure, EStateM.pure, level, nonzero,
      Bool.and_self, ↓reduceIte, PreSail.readReg_apply, pstate_get, el0, lower]
  unfold AArch64_SystemAccessTrap
  refine lead_bindv ⟨s, gate, rfl, rfl, rfl, rfl⟩ fun t same => ?_
  have passed : ArmFull.assert true "sail-inputs/03-v8_base.sail:33923.86-33923.87" t = .ok () t :=
    rfl
  refine lr_keep same ⟨t, passed, rfl, rfl, rfl, rfl⟩ fun u stable => ?_
  refine lr (x := ThisInstrAddr 64) stable (step_pcQuery s) fun v afterPC => ?_
  refine lr (x := ThisInstr ()) afterPC (step_wordQuery s) fun u stable => ?_
  obtain ⟨record, produced, kind, noPa⟩ := scalarSystemSyndrome_keeps (Register.«__ThisInstr».get
    s.regs) ec u
    (stable.1.symm ▸ a64) (stable.1.symm ▸ aa64) supported
  refine lr_keep (x := AArch64_SystemAccessTrapSyndrome (Register.«__ThisInstr».get s.regs) ec) (v
    := record)
    stable produced fun before _ => ?_
  let action : SailM Unit := AArch64_TakeException target record s.regs._PC 0
  change Lead action before _
  exact lead_refl action before _ ⟨record, kind, noPa, rfl⟩

end IsaWitness.Std.UserView.Decode
end
