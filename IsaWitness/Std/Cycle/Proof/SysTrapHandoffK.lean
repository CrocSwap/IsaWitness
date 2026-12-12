/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Handoff.Internal.SystemTrapClasses
public import IsaWitness.Std.Cycle.Proof.SysIssBits
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.SystemTrapEntry

/-! # D391 SysTrapHandoffK: the system access trap handoff with the kind and syndrome

A version beside `systemTrapClasses_handoff` (rule 7). The record handed to `AArch64_TakeException` has the exception
kind fixed by the class argument (0: uncategorized, 7: FP/SIMD access, 24: system register), and for class 24 its
syndrome carries the MSR/MRS fields of the live instruction word (`systemTrapClasses_handoffK`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Drive IsaWitness.Std.Translate.Proof IsaWitness.Std.UserView.Decode
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1500000

public section

private theorem trapSyndromeK (word : BitVec 32) (s : State) :
    ∃ record, Keeps (AArch64_SystemAccessTrapSyndrome word 24) s record ∧
      record.exceptype = .Exception_SystemRegisterTrap ∧ record.pavalid = false ∧
      (let w := Register.«__ThisInstr».get s.regs
       record.syndrome.extractLsb' 20 2 = w.extractLsb' 19 2 ∧ record.syndrome.extractLsb' 17 3 = w.extractLsb' 5 3 ∧
       record.syndrome.extractLsb' 14 3 = w.extractLsb' 16 3 ∧ record.syndrome.extractLsb' 10 4 = w.extractLsb' 12 4 ∧
       record.syndrome.extractLsb' 5 5 = w.extractLsb' 0 5 ∧ record.syndrome.extractLsb' 1 4 = w.extractLsb' 8 4 ∧
       record.syndrome.extractLsb' 0 1 = w.extractLsb' 21 1) := by
  let t := bumpState 2414 s
  have report : ∃ record : ExceptionRecord, Keeps (ExceptionSyndrome .Exception_SystemRegisterTrap) t record ∧
      record.exceptype = .Exception_SystemRegisterTrap ∧ record.pavalid = false :=
    ⟨_, ⟨_, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨record, produced, kind, noPa⟩ := report
  have drawn : ∃ discarded, (do let l ← PreSail.occLabel 2414; undefined_ExceptionRecord l () : SailM ExceptionRecord) s =
      .ok discarded t := ⟨_, rfl⟩
  obtain ⟨_, exactDraw⟩ := drawn
  obtain ⟨before, selected, same⟩ := produced
  have wordRead : ThisInstr () before = .ok (Register.«__ThisInstr».get before.regs) before := rfl
  let instr := Register.«__ThisInstr».get before.regs
  let bits := Sail.BitVec.updateSubrange record.syndrome 21 20 (Sail.BitVec.extractLsb instr 20 19)
  let bits := Sail.BitVec.updateSubrange bits 19 17 (Sail.BitVec.extractLsb instr 7 5)
  let bits := Sail.BitVec.updateSubrange bits 16 14 (Sail.BitVec.extractLsb instr 18 16)
  let bits := Sail.BitVec.updateSubrange bits 13 10 (Sail.BitVec.extractLsb instr 15 12)
  let bits := Sail.BitVec.updateSubrange bits 9 5 (Sail.BitVec.extractLsb instr 4 0)
  let bits := Sail.BitVec.updateSubrange bits 4 1 (Sail.BitVec.extractLsb instr 11 8)
  let bits := BitVec.update bits 0 (Bit (BitVec.setWidth 1 (BitVec.join1 [BitVec.access instr 21])))
  let report : ExceptionRecord := { record with syndrome := bits }
  have ran : AArch64_SystemAccessTrapSyndrome word 24 s = .ok report before := by
    unfold AArch64_SystemAccessTrapSyndrome
    simp only [Regime.bind_okS exactDraw, Regime.bind_okS selected, Regime.bind_okS wordRead]
    rfl
  have fields := sysIss_fields record.syndrome instr
  have hregs : before.regs = s.regs := same.1
  have hw : instr = Register.«__ThisInstr».get s.regs := by
    show Register.«__ThisInstr».get before.regs = _
    rw [hregs]
  refine ⟨report, ⟨before, ran, same.1, same.2.1, same.2.2.1, same.2.2.2⟩, kind, noPa, ?_⟩
  rw [← hw]
  exact fields

private theorem scalarSystemSyndromeK (word : BitVec 32) (ec : Int) (s : State)
    (a64 : s.regs.PSTATE.nRW = 0#1) (aa64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (supported : ec = 0 ∨ ec = 7 ∨ ec = 24) :
    ∃ record, Keeps (AArch64_SystemAccessTrapSyndrome word ec) s record ∧ record.pavalid = false ∧
      (ec = 0 → record.exceptype = .Exception_Uncategorized) ∧
      (ec = 7 → record.exceptype = .Exception_AdvSIMDFPAccessTrap) ∧
      (ec = 24 → record.exceptype = .Exception_SystemRegisterTrap ∧
        (let w := Register.«__ThisInstr».get s.regs
         record.syndrome.extractLsb' 20 2 = w.extractLsb' 19 2 ∧ record.syndrome.extractLsb' 17 3 = w.extractLsb' 5 3 ∧
         record.syndrome.extractLsb' 14 3 = w.extractLsb' 16 3 ∧ record.syndrome.extractLsb' 10 4 = w.extractLsb' 12 4 ∧
         record.syndrome.extractLsb' 5 5 = w.extractLsb' 0 5 ∧ record.syndrome.extractLsb' 1 4 = w.extractLsb' 8 4 ∧
         record.syndrome.extractLsb' 0 1 = w.extractLsb' 21 1)) := by
  rcases supported with rfl | rfl | rfl
  · exact ⟨_, ⟨_, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun _ => rfl, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
  · let t := bumpState 2414 s
    let after := bumpState 6 (bumpState 137 (bumpState 721 t))
    let c := bumpState 725 after
    let final := bumpState 726 c
    obtain ⟨discarded, draw⟩ : ∃ v,
        (do let l ← ArmFull.occLabel 2414; undefined_ExceptionRecord l () : SailM ExceptionRecord) s =
        .ok v t := ⟨_, rfl⟩
    obtain ⟨report, made, kind, noPa⟩ : ∃ r, ExceptionSyndrome .Exception_AdvSIMDFPAccessTrap t = .ok r after ∧
        r.exceptype = .Exception_AdvSIMDFPAccessTrap ∧ r.pavalid = false := ⟨_, rfl, rfl, rfl⟩
    obtain ⟨cv, cond⟩ : ∃ v, undefined_bitvector_at (nextLabel 725 after) 4 c = .ok v c := ⟨_, rfl⟩
    obtain ⟨sv, synd⟩ : ∃ v, undefined_bitvector_at (nextLabel 726 c) 5 final = .ok v final := ⟨_, rfl⟩
    let value := Sail.BitVec.updateSubrange (BitVec.update sv 4 (Bit 1#1)) 3 0 0b1110#4
    let actual := { report with syndrome := Sail.BitVec.updateSubrange report.syndrome 24 20 value }
    have state64 := usingAArch32_run final
      (show final.regs.PSTATE.nRW = 0#1 from a64) (show featureAt final.regs .FEAT_AA64EL0 = true from aa64)
    have condition : ConditionSyndrome () after = .ok value final := by
      simp only [ConditionSyndrome, Bind.bind, EStateM.bind, occLabel_run, cond, synd, state64,
        Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure, value, c, final]
    refine ⟨actual, ⟨final, ?_, rfl, rfl, rfl, rfl⟩, noPa, fun h => absurd h (by decide), fun _ => kind,
      fun h => absurd h (by decide)⟩
    unfold AArch64_SystemAccessTrapSyndrome
    simp only [Regime.bind_okS draw, Regime.bind_okS made, Regime.bind_okS condition, actual]
    rfl
  · obtain ⟨report, kept, kind, noPa, iss⟩ := trapSyndromeK word s
    exact ⟨report, kept, noPa, fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨kind, iss⟩⟩

/-- **The handoff with kind and syndrome.** -/
theorem systemTrapClasses_handoffK (target : BitVec 2) (ec : Int) (s : State)
    (el0 : s.regs.PSTATE.EL = EL0) (upper : target ≠ EL0)
    (available : haveEL s.regs target = true) (a64 : s.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt s.regs .FEAT_AA64EL0 = true) (supported : ec = 0 ∨ ec = 7 ∨ ec = 24) :
    Lead (AArch64_SystemAccessTrap target ec) s (fun next => ∃ record,
      record.pavalid = false ∧ next = AArch64_TakeException target record s.regs._PC 0 ∧
      (ec = 0 → record.exceptype = .Exception_Uncategorized) ∧
      (ec = 7 → record.exceptype = .Exception_AdvSIMDFPAccessTrap) ∧
      (ec = 24 → record.exceptype = .Exception_SystemRegisterTrap ∧
        (let w := Register.«__ThisInstr».get s.regs
         record.syndrome.extractLsb' 20 2 = w.extractLsb' 19 2 ∧ record.syndrome.extractLsb' 17 3 = w.extractLsb' 5 3 ∧
         record.syndrome.extractLsb' 14 3 = w.extractLsb' 16 3 ∧ record.syndrome.extractLsb' 10 4 = w.extractLsb' 12 4 ∧
         record.syndrome.extractLsb' 5 5 = w.extractLsb' 0 5 ∧ record.syndrome.extractLsb' 1 4 = w.extractLsb' 8 4 ∧
         record.syndrome.extractLsb' 0 1 = w.extractLsb' 21 1))) := by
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
  have passed : ArmFull.assert true "sail-inputs/03-v8_base.sail:33923.86-33923.87" t = .ok () t := rfl
  refine lr_keep same ⟨t, passed, rfl, rfl, rfl, rfl⟩ fun u stable => ?_
  refine lr (x := ThisInstrAddr 64) stable (pcQuery s) fun v afterPC => ?_
  refine lr (x := ThisInstr ()) afterPC (wordQuery s) fun u stable => ?_
  obtain ⟨record, produced, noPa, k0, k7, k24⟩ := scalarSystemSyndromeK (Register.«__ThisInstr».get s.regs) ec u
    (stable.1.symm ▸ a64) (stable.1.symm ▸ aa64) supported
  have hu : u.regs = s.regs := stable.1
  rw [hu] at k24
  refine lr_keep (x := AArch64_SystemAccessTrapSyndrome (Register.«__ThisInstr».get s.regs) ec) (v := record)
    stable produced fun before _ => ?_
  let action : SailM Unit := AArch64_TakeException target record s.regs._PC 0
  change Lead action before _
  exact lead_refl action before _ ⟨record, noPa, rfl, k0, k7, k24⟩

end
end IsaWitness.Std.Cycle.Proof
