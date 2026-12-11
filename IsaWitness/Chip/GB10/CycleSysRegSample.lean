/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Std.Forms.System.Registers
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSysReg
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSysReg
public import IsaWitness.Std.Arch.SysTableRows
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.UserView.Leak.Internal.LeakKey
public import Sail.AbstractRealRat

/-! Concrete GB10 VHE reached-safe state-pair audit samples for the EL0
`MRS` (`Mrs.fullWitness`) and `MSR` register (`Msr.fullWitness`) step
certificates, using `NZCV` (`op0=3, op1=3, crn=4, crm=2, op2=0`) on
`vheWitness (-1)`. -/

namespace IsaWitness.Chip.GB10

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Leak IsaWitness.Std.UserView IsaWitness.Std.Forms.System
open IsaWitness.Std.UserView.Decode IsaWitness.Std.Regime
open IsaWitness.Chip IsaWitness.Chip.GB10

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

private def sysRegPrivateByte : Nat := 0x80000400

private noncomputable def sysRegEntryState (value : BitVec 8) : IsaWitness.Std.State :=
  let s := vheWitness (-1)
  { s with mem := s.mem.insert sysRegPrivateByte value }

private theorem sysRegLow :
    LowEq (· = sysRegPrivateByte) (sysRegEntryState 0#8) (sysRegEntryState 1#8) := by
  refine ⟨(lowEq_refl (· = sysRegPrivateByte) (sysRegEntryState 0#8)).regs, ?_, rfl⟩
  intro pa outside
  have away : (sysRegPrivateByte == pa) = false := beq_eq_false_iff_ne.mpr (Ne.symm outside)
  simp only [sysRegEntryState, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert,
    away, Bool.false_eq_true, ite_false]

private theorem sysRegMemNeq :
    (sysRegEntryState 0#8).mem.get? sysRegPrivateByte ≠
      (sysRegEntryState 1#8).mem.get? sysRegPrivateByte := by
  simp only [sysRegEntryState, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert,
    beq_self_eq_true, ↓reduceIte]
  decide

private theorem sysRegReady (form : Form) (value : BitVec 8)
    (hlt : (-1 : Int) < form.seeIndex) (hfloor : form.seeFloor = none) :
    UserReady form (sysRegEntryState value) := by
  have base : UserReady form (vheWitness (-1)) :=
    (gb10_discharges_L1 (vheWitnessMatches (-1)) (vheWitnessMairReady (-1))).userReady
      form rfl rfl hlt (by intro _ f; rw [hfloor] at f; cases f)
  cases base
  constructor <;> assumption

private theorem sysRegWriteReady (value : BitVec 8) :
    SysTable.writeReady (sysRegEntryState value).regs = true := by
  change SysTable.writeReady (vheWitness (-1)).regs = true
  decide +kernel

private theorem sysRegBtiOnCtx {Fields : Type} {c : Case Fields}
    (hctx : c.ctx = [.feature .FEAT_BTI true]) (value : BitVec 8) :
    c.ctx.Holds (sysRegEntryState value).regs := by
  intro atom present
  rw [hctx] at present
  have eq : atom = .feature .FEAT_BTI true := List.mem_singleton.mp present
  subst atom
  rfl

private theorem checkNV_false_of_el0 (op0 op1 crn crm op2 : Int) {s : State}
    (hel : s.regs.PSTATE.EL = EL0) :
    AArch64_CheckNVCondsIfCurrentEL op0 op1 crn crm op2 s = .ok false s := by
  unfold AArch64_CheckNVCondsIfCurrentEL HaveNVExt
  simp only [bind, EStateM.bind, pure, EStateM.pure, feature_run]
  cases featureAt s.regs .FEAT_NV <;>
    simp only [EStateM.bind, EStateM.pure, PreSail.readReg_apply, Register.PSTATE, hel, EL0, EL1,
      BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_false]

-- 1. MRS X0, NZCV (Mrs.fullWitness)
private def mrsNzcvFields : Mrs.Fields := ⟨1#1, 3#3, 4#4, 2#4, 0#3, 0#5⟩

private noncomputable def mrsCase : Case Mrs.Fields :=
  Mrs.fullWitness.spec.cases[1]'(by decide +kernel)

private theorem mrsUndefSafe : ProgUndefSafe (mrsCase.prog Rat mrsNzcvFields) := by
  change ProgUndefSafe (BtiStep.decodePrefix Mrs.form.seeIndex [] (Mrs.fullBody true mrsNzcvFields))
  simp [BtiStep.decodePrefix, BtiStep.bumps, Mrs.fullBody, Mrs.fullExec, EodCases.eodW,
    EodCases.bteCall, callBody, beforeCall, ProgUndefSafe]

private theorem mrsNzcv_entry :
    SysRegEl0Entry Mrs.selector mrsNzcvFields (sysRegEntryState 0#8) (sysRegEntryState 1#8) :=
  ⟨⟨.nzcv, by decide⟩, rfl, rfl, sysRegWriteReady _, sysRegWriteReady _⟩

private theorem mrsNzcv_run_of {s : State}
    (hregs : s.regs = Register.SEE.set Mrs.form.seeIndex (vheWitness (-1)).regs) :
    ∃ t, (do Mrs.access mrsNzcvFields; Mrs.execute mrsNzcvFields) s = .ok () t ∧
      t.regs._PC = (vheWitness (-1)).regs._PC := by
  have hrun : (do Mrs.access mrsNzcvFields; Mrs.execute mrsNzcvFields) s = SysTable.nzcvRead.run 0#5 s := rfl
  have hpre : SysTable.nzcvRead.pre s.regs = true := by
    rw [hregs]
    change SysTable.accessReady (Register.SEE.set Mrs.form.seeIndex (vheWitness (-1)).regs) = true
    decide +kernel
  rw [hrun, SysTable.nzcvRead_sound 0#5 s hpre]
  refine ⟨SysTable.readEffect SysTable.nzcvRead 0#5 s, ?_, ?_⟩
  · simp only [SysRow.prog, Prog.run_test, hpre, ite_true, Prog.run_skip,
      show SysTable.nzcvRead.dir = .read from rfl, Prog.run_peek, LdstKit.setX, Prog.run_setRegs, Prog.run_done,
      SysTable.readEffect, skipState_regs]
  · simp only [SysTable.readEffect]
    rw [hregs]
    rfl

private theorem mrsNzcv_run (value : BitVec 8) :
    ∃ t, (mrsCase.prog Rat mrsNzcvFields).run (sysRegEntryState value) = .ok () t ∧
      t.regs._PC = (vheWitness (-1)).regs._PC := by
  change ∃ t, (BtiStep.decodePrefix Mrs.form.seeIndex [] (Mrs.fullBody true mrsNzcvFields)).run
      (sysRegEntryState value) = .ok () t ∧ t.regs._PC = (vheWitness (-1)).regs._PC
  have hbti : btiFault { sysRegEntryState value with
      regs := Register.SEE.set Mrs.form.seeIndex (sysRegEntryState value).regs } = false := rfl
  simp only [BtiStep.decodePrefix, BtiStep.bumps, List.foldr, Prog.run_setRegs, Mrs.fullBody,
    EodCases.eodW, Prog.run_test, hbti, Bool.false_eq_true, ↓reduceIte, Mrs.fullExec_run]
  exact mrsNzcv_run_of rfl

/-- Concrete GB10 VHE reached-safe state-pair witness for `MRS` (`Mrs.fullWitness`). -/
public theorem mrs_pair_sample :
    ∃ c ∈ Mrs.fullWitness.spec.cases, ∃ (x : Mrs.Fields) (s t a b : IsaWitness.Std.State),
      UserReady Mrs.form s ∧ UserReady Mrs.form t ∧ c.ctx.Holds s.regs ∧ c.ctx.Holds t.regs ∧
      SysRegEl0Entry Mrs.selector x s t ∧
      s.mem.get? 0x80000400 ≠ t.mem.get? 0x80000400 ∧
      ProgSafeOn (· = s) (c.prog Rat x) ∧ ProgSafeOn (· = t) (c.prog Rat x) ∧
      LowEq (· = 0x80000400) s t ∧
      (c.prog Rat x).run s = .ok () a ∧ (c.prog Rat x).run t = .ok () b ∧
      a.regs._PC = b.regs._PC := by
  obtain ⟨a, ha, hpca⟩ := mrsNzcv_run 0#8
  obtain ⟨b, hb, hpcb⟩ := mrsNzcv_run 1#8
  exact ⟨mrsCase, List.getElem_mem (n := 1) _, mrsNzcvFields,
    sysRegEntryState 0#8, sysRegEntryState 1#8, a, b,
    sysRegReady _ _ (by decide) rfl, sysRegReady _ _ (by decide) rfl,
    sysRegBtiOnCtx rfl _, sysRegBtiOnCtx rfl _, mrsNzcv_entry, sysRegMemNeq,
    ProgSafeOn.of_ok mrsUndefSafe ha, ProgSafeOn.of_ok mrsUndefSafe hb,
    sysRegLow, ha, hb, hpca.trans hpcb.symm⟩

-- 2. MSR NZCV, X0 (Msr.fullWitness)
private def msrNzcvFields : Msr.Fields := ⟨1#1, 3#3, 4#4, 2#4, 0#3, 0#5⟩

private noncomputable def msrCase : Case Msr.Fields :=
  Msr.fullWitness.spec.cases[1]'(by decide +kernel)

private theorem msrUndefSafe : ProgUndefSafe (msrCase.prog Rat msrNzcvFields) := by
  change ProgUndefSafe (BtiStep.decodePrefix Msr.form.seeIndex [] (Msr.fullBody true msrNzcvFields))
  simp [BtiStep.decodePrefix, BtiStep.bumps, Msr.fullBody, Msr.fullExec, EodCases.eodW,
    EodCases.bteCall, callBody, beforeCall, ProgUndefSafe]

private theorem msrNzcv_entry :
    SysRegEl0Entry Msr.selector msrNzcvFields (sysRegEntryState 0#8) (sysRegEntryState 1#8) :=
  ⟨⟨.nzcv, by decide⟩, rfl, rfl, sysRegWriteReady _, sysRegWriteReady _⟩

private theorem msrNzcv_run_of {s : State}
    (hregs : s.regs = Register.SEE.set Msr.form.seeIndex (vheWitness (-1)).regs) :
    ∃ t, (do Msr.access msrNzcvFields; Msr.execute msrNzcvFields) s = .ok () t ∧
      t.regs._PC = (vheWitness (-1)).regs._PC := by
  have hrun : (do Msr.access msrNzcvFields; Msr.execute msrNzcvFields) s = SysTable.nzcvWrite.run 0#5 s := rfl
  have hpre : SysTable.nzcvWrite.pre s.regs = true := by
    rw [hregs]
    change SysTable.writeReady (Register.SEE.set Msr.form.seeIndex (vheWitness (-1)).regs) = true
    decide +kernel
  rw [hrun, SysTable.nzcvWrite_sound 0#5 s hpre]
  refine ⟨SysTable.writeEffect SysTable.nzcvWrite 0#5 s, ?_, ?_⟩
  · simp only [SysRow.prog, Prog.run_test, hpre, ite_true, Prog.run_skip,
      show SysTable.nzcvWrite.dir = .write from rfl, Prog.run_peek, Prog.run_setRegs, Prog.run_done,
      SysTable.writeEffect, skipState_regs]
  · simp only [SysTable.writeEffect]
    rw [hregs]
    rfl

private theorem msrNzcv_run (value : BitVec 8) :
    ∃ t, (msrCase.prog Rat msrNzcvFields).run (sysRegEntryState value) = .ok () t ∧
      t.regs._PC = (vheWitness (-1)).regs._PC := by
  change ∃ t, (BtiStep.decodePrefix Msr.form.seeIndex [] (Msr.fullBody true msrNzcvFields)).run
      (sysRegEntryState value) = .ok () t ∧ t.regs._PC = (vheWitness (-1)).regs._PC
  have hbti : btiFault { sysRegEntryState value with
      regs := Register.SEE.set Msr.form.seeIndex (sysRegEntryState value).regs } = false := rfl
  simp only [BtiStep.decodePrefix, BtiStep.bumps, List.foldr, Prog.run_setRegs, Msr.fullBody,
    EodCases.eodW, Prog.run_test, hbti, Bool.false_eq_true, ↓reduceIte, Msr.fullExec_run]
  exact msrNzcv_run_of rfl

/-- Concrete GB10 VHE reached-safe state-pair witness for `MSR` register (`Msr.fullWitness`). -/
public theorem msr_pair_sample :
    ∃ c ∈ Msr.fullWitness.spec.cases, ∃ (x : Msr.Fields) (s t a b : IsaWitness.Std.State),
      UserReady Msr.form s ∧ UserReady Msr.form t ∧ c.ctx.Holds s.regs ∧ c.ctx.Holds t.regs ∧
      SysRegEl0Entry Msr.selector x s t ∧
      s.mem.get? 0x80000400 ≠ t.mem.get? 0x80000400 ∧
      ProgSafeOn (· = s) (c.prog Rat x) ∧ ProgSafeOn (· = t) (c.prog Rat x) ∧
      LowEq (· = 0x80000400) s t ∧
      (c.prog Rat x).run s = .ok () a ∧ (c.prog Rat x).run t = .ok () b ∧
      a.regs._PC = b.regs._PC := by
  obtain ⟨a, ha, hpca⟩ := msrNzcv_run 0#8
  obtain ⟨b, hb, hpcb⟩ := msrNzcv_run 1#8
  exact ⟨msrCase, List.getElem_mem (n := 1) _, msrNzcvFields,
    sysRegEntryState 0#8, sysRegEntryState 1#8, a, b,
    sysRegReady _ _ (by decide) rfl, sysRegReady _ _ (by decide) rfl,
    sysRegBtiOnCtx rfl _, sysRegBtiOnCtx rfl _, msrNzcv_entry, sysRegMemNeq,
    ProgSafeOn.of_ok msrUndefSafe ha, ProgSafeOn.of_ok msrUndefSafe hb,
    sysRegLow, ha, hb, hpca.trans hpcb.symm⟩


end IsaWitness.Chip.GB10
