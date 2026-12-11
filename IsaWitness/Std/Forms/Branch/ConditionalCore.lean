/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.Branch.Address
public import IsaWitness.Std.Forms.Conditional.Common
public import IsaWitness.Std.Forms.Branch.ConditionalCore.Defs
import all IsaWitness.Std.Forms.Branch.ConditionalCore.Defs

@[expose] public section

/-! Conditional direct branch programs, including the non-taken profiling path. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdAccess

namespace IsaWitness.Std.Forms.Branch.Cond

set_option autoImplicit false

private theorem unknown64_run (s : State) :
    __UNKNOWN_bits 64 s = (Undef.bits 64).run (nextLabel 6 s) (bumpState 6 s) := by
  simp only [__UNKNOWN_bits, bind, EStateM.bind, occLabel_run, Functor.map, EStateM.map, Undef.run]
  change (match undefined_bitvector_at (nextLabel 6 s) 64 (bumpState 6 s) with
      | .ok v t => .ok (Sail.BitVec.castWidth v) t
      | .error e t => .error e t) = undefined_bitvector_at (nextLabel 6 s) 64 (bumpState 6 s)
  cases undefined_bitvector_at (nextLabel 6 s) 64 (bumpState 6 s) <;>
    simp only [Sail.BitVec.castWidth_eq]

-- CORE: the non-taken path supplies the actual unknown target to SPE, including its oracle label.
theorem notTaken_run (s : State) :
    (notTaken.run s) = BranchNotTaken .BranchType_DIR true s := by
  cases h : featureAt s.regs .FEAT_SPE <;>
    simp only [notTaken, BranchNotTaken, HaveStatisticalProfiling, feature_run, h, testRegs, Prog.run_test,
      Prog.run_choose, Prog.run_done, Prog.run_call, Call.run, ProfOp.run, bind, EStateM.bind,
      pure, EStateM.pure, unknown64_run, Bool.false_eq_true, ↓reduceIte]
  cases (Undef.bits 64).run (nextLabel 6 s) (bumpState 6 s) with
  | error => rfl
  | ok target t =>
      cases hs : SPEBranch target .BranchType_DIR true false t with
      | error => simp only [hs]
      | ok u t' => cases u; simp only [hs]

open IsaWitness.Std.Forms.Branch.Cond (target)

theorem program_reads (cond : BitVec 4) (imm : BitVec 19) : (program cond imm).Reads reads := by
  apply Prog.Reads.bump
  apply testRegs_reads
  · intro r r' h
    have same := congrArg (fun q : Regs => Conditional.holds cond q.PSTATE) (h .nzcv (by decide))
    simpa [Loc.copy, Conditional.holds] using same
  · apply Prog.Reads.peek
    · intro r r' h
      exact congrArg (fun pc => pc + sign_extend (imm +++ 0#2) 64) (agree_PC h (by decide))
    · intro addr
      exact branchProg_reads (fun l hm => List.mem_append_right _ (List.mem_cons_of_mem _ hm)) addr _ _
  · apply testRegs_reads
    · intro r r' h
      exact featureAt_congr (agree_features h (by decide)) _
    · exact .choose (fun _ => .call (fun _ _ _ => rfl) (fun _ => .done))
    · exact .done

theorem execute_run (cond : BitVec 4) (imm : BitVec 19) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    execute_aarch64_instrs_branch_conditional_cond cond (sign_extend (imm +++ 0#2) 64) s =
      (program cond imm).run s := by
  have cfg' : ReadyBtiStep.ExecutionConfig (bumpState 669 s).regs := cfg
  simp only [execute_aarch64_instrs_branch_conditional_cond, Conditional.condition_run, bind,
    EStateM.bind, PC_read, program, Prog.run_bump, testRegs, Prog.run_test,
    Prog.run_peek, notTaken_run, Regime.bump_regs, branchProg_run _ _ _ _ cfg']
  cases Conditional.holds cond s.regs.PSTATE <;> rfl

end IsaWitness.Std.Forms.Branch.Cond
