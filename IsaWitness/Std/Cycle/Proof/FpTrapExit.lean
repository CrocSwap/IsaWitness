/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.ScalarFP.Exception
public import IsaWitness.Std.Cycle.Proof.SystemTrapProjection
public import IsaWitness.Std.Cycle.Proof.S3El3TrapsGap
public import IsaWitness.Std.Cycle.Proof.S3ExcCalls
public import IsaWitness.Std.UserView.Decode.Handoff.Internal.NonMemoryExceptionHandoff
public import IsaWitness.Std.Cycle.Proof.TakenRegsFPDefs
public import IsaWitness.Std.Cycle.Proof.SvcCallEsr
public import IsaWitness.Std.Arch.Exception.Ec
import all IsaWitness.Std.Cycle.Proof.TakenRegsFPDefs
import all IsaWitness.Std.Forms.ScalarFP.Exception
import all IsaWitness.Std.Forms.ScalarFP.Exception.Defs
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2

/-! # D387: the projected exit of the scalar FP trap program

`takeFP_exit`: from an execute state `t` (`ExecW sX t`), the FP trap program `takeFP e` (the `Prog` form of
`AArch64_FPTrappedException`, `trapProgram_run`) ends in a taken exception at a ready epilogue whose entry syndrome
has EC `0x2C` (`fpTrapExit`) and whose user projection equals `t`'s. `takeFP_exit_of_taken` is the same for every
taken result; the program has no other result. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Forms.ScalarFP
open IsaWitness.Std.SimdAccess IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive IsaWitness.Std.Regime
open IsaWitness.Std.UserView.Decode
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

/-- **The FP trap's projected exit.** -/
theorem takeFP_exit {sX t : State} (h : ExecW sX t) (e : FPExc) :
    ∃ out, (takeFP e).run t = .error (.User (.Error_ExceptionTaken ())) out ∧
      CycleEpilogueReady out ∧ fpTrapExit out ∧ projRegs out = projRegs t ∧
      ∀ u, SyncEnd out u → projRegs u = projRegs t := by
  obtain ⟨phase, ⟨sync, enc⟩, _, _, _, _⟩ := execW_iff.1 h
  have user := ((cycleExecReady_iff t).1 phase).1.user
  have cfg := execConfig_of_ready phase sync
  obtain ⟨acc, draw⟩ := undef_pure (.bits 8) trivial (nextLabel 6 t) (bumpState 6 t)
  let t2 := bumpState 8 (bumpState 6 t)
  have cfg2 : ReadyBtiStep.ExecutionConfig t2.regs := cfg
  have run1 : (takeFP e).run t =
      (trapProgram (BitVec.update acc (cumulativeBit e) (Bit 1#1))).run t2 := by
    simp only [takeFP, Prog.run_choose, draw, Prog.run_bump]
    rfl
  rw [run1, ← trapProgram_run false _ t2 cfg2]
  obtain ⟨Y, s', ⟨record, kind, _, noPa, hY⟩, same, runEq⟩ :=
    UserView.Decode.fpTrappedException_handoff false (BitVec.update acc (cumulativeBit e) (Bit 1#1)) t2 cfg2
  let target := if el2At t2.regs && hcrTge t2.regs then EL2 else EL1
  have same' : Exception.Drive.Same t s' := same
  have lvl : target = EL1 ∨ target = EL2 ∨ target = EL3 := by
    unfold target
    split
    · exact .inr (.inl rfl)
    · exact .inl rfl
  have on2 : target = EL2 → (el2Enabled t).1 = true := by
    intro he
    unfold target at he
    split at he
    · rename_i hc
      exact el2Enabled_of_el2At user (Bool.and_eq_true_iff.1 hc).1
    · exact absurd he (by decide)
  have avail : haveEL t.regs target = true := by
    rcases lvl with he | he | he
    · rw [he]; rfl
    · rw [he]; exact el2Enabled_haveEL t (on2 he)
    · exact absurd he (by unfold target; split <;> decide)
  have live : EntryLivenessKind record.exceptype := by
    rw [kind]; exact (entryLivenessKind_iff _).2 (by simp)
  obtain ⟨out, taken, ep, hRec, _⟩ := takeException_taken_any target (lvl.imp_right (fun h => h)) record t.regs._PC 0 t s'
    phase sync (by rw [thisInstrA64_iff.1 enc]; intro e; cases e) same' avail on2
    ((entryLivenessKindExt_iff _).2 (.inl live)) noPa
  have proj := faultingPC_projection phase sync same' lvl avail on2 taken
  -- the entry syndrome's class
  obtain ⟨q, d, hq, -, -, -, -, hesr, -⟩ := hRec
  have hEL : out.regs.PSTATE.EL = target := proj.1
  have lv12 : target = EL1 ∨ target = EL2 := by
    unfold target; split
    · exact .inr rfl
    · exact .inl rfl
  have hentry : Release.Boundary.entryEsr out = out.regs.bank_BitVec_64 (esrOf target) := by
    unfold Release.Boundary.entryEsr
    rcases lv12 with he | he <;> rw [hEL, he] <;> first | rfl | simp [esrOf, EL1, EL2]
  have hreports : reports record = true := by simp [reports, kind] <;> decide
  have hlt : t.regs.PSTATE.EL.toNat < target.toNat := by
    rw [user.el0]; rcases lv12 with he | he <;> rw [he] <;> decide
  have hU : Query (UsingAArch32 ()) t false :=
    usingAArch32_false t user.aarch64 (by simp [user.aa64el0])
  have hT : t.regs.«__ThisInstrEnc» ≠ .__T16 := by
    rw [thisInstrA64_iff.1 enc]; intro e; cases e
  have hcl := exceptionClassLowerV2 .Exception_FPTrappedException 0x2C target t rfl hlt hU hT
  have hq11 := hq.2.2.2.2.2.2.2.2.2.2.1 hreports
  have hx : entryExc target record q.nv2 = record := by
    have hne : (Exception.Exception_FPTrappedException == Exception.Exception_NV2DataAbort) = false := by decide
    simp [entryExc, kind, hne]
  rw [hx, kind] at hq11
  obtain ⟨t1, e1, -⟩ := hq11
  obtain ⟨t2', e2, -⟩ := hcl
  rw [e1] at e2
  have hec : q.ec = ((0x2C : Nat) : Int) := by
    injection e2 with h1
    exact congrArg Prod.fst h1
  have hclass : ((Release.Boundary.entryEsr out).toNat >>> 26) % 64 = 0x2C := by
    rw [hentry, hesr hreports, esrValue_class, hec]
    decide
  have fx : fpTrapExit out := by
    unfold fpTrapExit
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat]
    exact hclass
  refine ⟨out, ?_, ep, fx, proj.2.2.2.1, proj.2.2.2.2.2⟩
  rw [runEq, hY]
  exact taken

/-- **The FP trap's projected exit, for every taken result.** -/
theorem takeFP_exit_of_taken {sX t out : State} (h : ExecW sX t) (e : FPExc)
    (hrun : (takeFP e).run t = .error (.User (.Error_ExceptionTaken ())) out) :
    CycleEpilogueReady out ∧ fpTrapExit out ∧ projRegs out = projRegs t := by
  obtain ⟨o, ho, ep, fx, pr, -⟩ := takeFP_exit h e
  rw [ho] at hrun
  cases hrun
  exact ⟨ep, fx, pr⟩

end
end IsaWitness.Std.Cycle.Proof
