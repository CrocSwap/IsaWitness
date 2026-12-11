/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.System.Core

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Forms.System.El0Calls
set_option autoImplicit false
set_option linter.unusedSimpArgs false

theorem hvc_run (imm : BitVec 16) (s : State) (el0 : s.regs.PSTATE.EL = 0#2) :
    execute_aarch64_instrs_system_exceptions_runtime_hvc imm s =
      .error (.User (.Error_Undefined ())) s := by
  have check : HaveEL EL2 s =
      .ok (featureAt s.regs .FEAT_AA64EL2 || featureAt s.regs .FEAT_AA32EL2) s := by
    cases aa64 : featureAt s.regs .FEAT_AA64EL2 <;>
      simp only [HaveEL, EL0, EL1, EL2, BitVec.reduceBEq, Bool.false_or, ↓reduceIte,
        Bool.false_eq_true, bind, EStateM.bind, pure, EStateM.pure, feature_run, aa64, Bool.true_or]
  cases enabled : (featureAt s.regs .FEAT_AA64EL2 || featureAt s.regs .FEAT_AA32EL2) <;>
    simp only [execute_aarch64_instrs_system_exceptions_runtime_hvc, bind_assoc, pure_bind,
      bind, EStateM.bind, check, enabled, pure, EStateM.pure, Bool.not_true, Bool.not_false,
      ↓reduceIte, Bool.false_eq_true, PreSail.readReg_apply, Register.PSTATE, el0, EL0,
      BitVec.reduceBEq, sailThrow, throw, throwThe, MonadExceptOf.throw, EStateM.throw] <;> rfl

theorem smc_run (imm : BitVec 16) (s : State) (el0 : s.regs.PSTATE.EL = 0#2) :
    execute_aarch64_instrs_system_exceptions_runtime_smc imm s =
      .error (.User (.Error_Undefined ())) (BtiStep.bumpsState [2412, 2413] s) := by
  let t := bumpState 2412 s
  obtain ⟨record, drawn⟩ : ∃ v, undefined_ExceptionRecord (nextLabel 2412 s) () t = .ok v t := ⟨_, rfl⟩
  have draw : undefined_ExceptionRecord (nextLabel 2412 s) () (bumpState 2412 s) = .ok record t :=
    drawn
  have el0' : (bumpState 2413 t).regs.PSTATE.EL = 0#2 := el0
  simp only [execute_aarch64_instrs_system_exceptions_runtime_smc, AArch64_CheckForSMCUndefOrTrap,
    bind, EStateM.bind, occLabel_run, pure, EStateM.pure, draw, PreSail.undefined_int_at,
    PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, PreSail.readReg_apply, Register.PSTATE,
    EL0, el0', BitVec.reduceBEq, ↓reduceIte, sailThrow, throw, throwThe, MonadExceptOf.throw,
    EStateM.throw, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil] <;> rfl

end IsaWitness.Std.Forms.System.El0Calls
