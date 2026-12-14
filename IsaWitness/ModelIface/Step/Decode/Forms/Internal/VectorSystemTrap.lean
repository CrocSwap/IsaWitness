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
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
  IsaWitness.Std.Translate.Proof
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxRecDepth 30000
namespace IsaWitness.Std.UserView.Decode
/-- The system trap prefix hands the checked syndrome to the architectural
exception entry at the faulting PC, including the choice updates of the prefix. -/
private theorem systemTrap_handoff_of_syndrome (target : BitVec 2) (ec : Int) (s : State)
    (el0 : s.regs.PSTATE.EL = EL0) (upper : target ≠ EL0) (available : haveEL s.regs target = true)
    (kindOK : Exception → Prop)
    (syndrome : ∀ u : State, Same s u → ∃ record,
      Keeps (AArch64_SystemAccessTrapSyndrome (Register.«__ThisInstr».get s.regs) ec) u record ∧
        kindOK record.exceptype ∧ record.pavalid = false) :
    Lead (AArch64_SystemAccessTrap target ec) s (fun next => ∃ record,
      kindOK record.exceptype ∧ record.pavalid = false ∧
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
  obtain ⟨record, produced, kind, noPa⟩ := syndrome u stable
  refine lr_keep (x := AArch64_SystemAccessTrapSyndrome (Register.«__ThisInstr».get s.regs) ec) (v
    := record)
    stable produced fun before _ => ?_
  let action : SailM Unit := AArch64_TakeException target record s.regs._PC 0
  change Lead action before _
  exact lead_refl action before _ ⟨record, kind, noPa, rfl⟩

/-- SVE and SME access traps generate their respective EC 25 and EC 29 records,
both with a non-physical address and the same faulting PC. -/
theorem vectorSystemTrap_handoff (target : BitVec 2) (ec : Int) (s : State)
    (el0 : s.regs.PSTATE.EL = EL0) (upper : target ≠ EL0) (available : haveEL s.regs target = true)
    (supported : ec = 25 ∨ ec = 29) :
    Lead (AArch64_SystemAccessTrap target ec) s (fun next => ∃ record,
      (record.exceptype = .Exception_SVEAccessTrap ∨ record.exceptype = .Exception_SMEAccessTrap) ∧
      record.pavalid = false ∧ next = AArch64_TakeException target record s.regs._PC 0) := by
  apply systemTrap_handoff_of_syndrome target ec s el0 upper available
    (fun kind => kind = .Exception_SVEAccessTrap ∨ kind = .Exception_SMEAccessTrap)
  intro u _
  rcases supported with rfl | rfl
  · exact ⟨_, ⟨_, rfl, rfl, rfl, rfl, rfl⟩, Or.inl rfl, rfl⟩
  · exact ⟨_, ⟨_, rfl, rfl, rfl, rfl, rfl⟩, Or.inr rfl, rfl⟩


end IsaWitness.Std.UserView.Decode
end
