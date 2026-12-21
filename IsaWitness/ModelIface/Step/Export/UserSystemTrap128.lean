/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.SystemTrapClasses

noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Drive IsaWitness.Std.Translate.Proof

namespace IsaWitness.ModelIface.Step.Export.UserSystemTrap128
set_option autoImplicit false
set_option Elab.async false

private theorem bind_okS_st {α β : Type} {x : SailM α} {k : α → SailM β}
    {s u : IsaWitness.Std.State} {a : α} (hx : x s = .ok a u) :
    (x >>= k) s = k a u := by
  change EStateM.bind x k s = k a u
  unfold EStateM.bind; rw [hx]

private theorem trap128Syndrome_keeps (word : BitVec 32) (s : IsaWitness.Std.State) :
    ∃ record, Keeps (AArch64_SystemAccessTrapSyndrome word 20) s record ∧
      record.exceptype = .Exception_SystemRegister128Trap ∧ record.pavalid = false := by
  let t := bumpState 2414 s
  let before := bumpState 6 (bumpState 137 (bumpState 721 t))
  obtain ⟨_, exactDraw⟩ : ∃ v,
      (do let l ← ArmFull.occLabel 2414; undefined_ExceptionRecord l () : SailM ExceptionRecord) s =
        .ok v t := ⟨_, rfl⟩
  obtain ⟨record, selected, kind, noPa⟩ : ∃ r,
      ExceptionSyndrome .Exception_SystemRegister128Trap t = .ok r before ∧
      r.exceptype = .Exception_SystemRegister128Trap ∧ r.pavalid = false := ⟨_, rfl, rfl, rfl⟩
  have wordRead : ThisInstr () before = .ok (Register.«__ThisInstr».get before.regs) before := rfl
  let instr := Register.«__ThisInstr».get before.regs
  let bits := Sail.BitVec.updateSubrange record.syndrome 21 20 (Sail.BitVec.extractLsb instr 20 19)
  let bits := Sail.BitVec.updateSubrange bits 19 17 (Sail.BitVec.extractLsb instr 7 5)
  let bits := Sail.BitVec.updateSubrange bits 16 14 (Sail.BitVec.extractLsb instr 18 16)
  let bits := Sail.BitVec.updateSubrange bits 13 10 (Sail.BitVec.extractLsb instr 15 12)
  let bits := Sail.BitVec.updateSubrange bits 9 6 (Sail.BitVec.extractLsb instr 4 1)
  let bits := Sail.BitVec.updateSubrange bits 4 1 (Sail.BitVec.extractLsb instr 11 8)
  let bits := BitVec.update bits 0
    (Bit (BitVec.setWidth 1 (BitVec.join1 [BitVec.access instr 21])))
  let report : ExceptionRecord := { record with syndrome := bits }
  refine ⟨report, ⟨before, ?_, rfl, rfl, rfl, rfl⟩, kind, noPa⟩
  unfold AArch64_SystemAccessTrapSyndrome
  simp only [bind_okS_st exactDraw, bind_okS_st selected, bind_okS_st wordRead, report]
  rfl

/-- System access trap class 0x14 (128-bit system register or instruction) forms its report from
the live instruction word and hands off to `AArch64_TakeException` at the faulting PC. -/
theorem systemTrap128_handoff
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
    (target : BitVec 2) (s : IsaWitness.Std.State)
    (el0 : s.regs.PSTATE.EL = EL0) (upper : target ≠ EL0)
    (available : haveEL s.regs target = true) :
    Lead (AArch64_SystemAccessTrap target 20) s (fun next => ∃ record,
      record.exceptype = .Exception_SystemRegister128Trap ∧ record.pavalid = false ∧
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
  refine lr (x := ThisInstrAddr 64) stable (UserView.Decode.step_pcQuery s) fun v afterPC => ?_
  refine lr (x := ThisInstr ()) afterPC (UserView.Decode.step_wordQuery s) fun u stable => ?_
  obtain ⟨record, produced, kind, noPa⟩ :=
    trap128Syndrome_keeps (Register.«__ThisInstr».get s.regs) u
  refine lr_keep (x := AArch64_SystemAccessTrapSyndrome (Register.«__ThisInstr».get s.regs) 20)
    (v := record) stable produced fun before _ => ?_
  let action : SailM Unit := AArch64_TakeException target record s.regs._PC 0
  change Lead action before _
  exact lead_refl action before _ ⟨record, kind, noPa, rfl⟩

/-- Re-export of `systemTrapClasses_handoff` for classes 0, 7, and 24. -/
theorem systemTrapClasses_handoff
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
    (target : BitVec 2) (ec : Int) (s : IsaWitness.Std.State)
    (el0 : s.regs.PSTATE.EL = EL0) (upper : target ≠ EL0)
    (available : haveEL s.regs target = true) (a64 : s.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt s.regs .FEAT_AA64EL0 = true) (supported : ec = 0 ∨ ec = 7 ∨ ec = 24) :
    Lead (AArch64_SystemAccessTrap target ec) s (fun next => ∃ record,
      (record.exceptype = .Exception_Uncategorized ∨ record.exceptype =
        .Exception_AdvSIMDFPAccessTrap ∨
        record.exceptype = .Exception_SystemRegisterTrap) ∧ record.pavalid = false ∧
      next = AArch64_TakeException target record s.regs._PC 0) :=
  UserView.Decode.systemTrapClasses_handoff target ec s el0 upper available a64 aa64 supported

end IsaWitness.ModelIface.Step.Export.UserSystemTrap128
end
