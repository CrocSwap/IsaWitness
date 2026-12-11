/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubImm.Core
public import IsaWitness.Std.Forms.Branch.ConditionalCore
public import IsaWitness.Std.Forms.Branch.CompareCore.Defs
import all IsaWitness.Std.Forms.Branch.CompareCore.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdAccess

namespace IsaWitness.Std.Forms.Branch.Compare

set_option autoImplicit false
set_option maxRecDepth 2048

private theorem readGpr_run (n : Nat) (s : State) (hn : n < 31) :
    get_R n s = .ok (gprValue n s.regs) s := by
  iterate 31 (rcases n with _ | n; · rfl)
  omega

theorem operand_run (sf : BitVec 1) (n : Nat) (s : State) (hn : n < 32) :
    ((Sail.BitVec.castWidth <$> X_read ((n : Int)) (size sf)) : SailM (BitVec (size sf))) s =
      .ok (operand sf n s.regs) s := by
  have hn' : n ≤ 31 := by omega
  have hassert : (((n : Int) ≥b 0) && ((n : Int) ≤b 31)) = true := by
    change (decide (0 ≤ (n : Int)) && decide ((n : Int) ≤ 31)) = true
    simp [show (n : Int) ≤ 31 by omega]
  have check : Sail.Int.toNatChecked ((n : Int)) = n := by simp [Sail.Int.toNatChecked]
  by_cases hx : n < 31
  · have neq : (((n : Int) != 31) : Bool) = true := by
      change ((n : Int) != 31) = true
      simp [show (n : Int) ≠ 31 by omega]
    have read := readGpr_run n s hx
    rcases AddSubImm.bit1_cases sf with rfl | rfl <;>
      simp (config := {decide := true}) only [X_read, hassert, neq, check, read, size, bind, EStateM.bind,
        ArmFull.assert, PreSail.assert, BitVec.reduceBEq, Bool.false_or, Bool.true_or, Bool.or_true,
        Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure, Functor.map, EStateM.map,
        Sail.BitVec.castWidth_eq, operand]
    all_goals simp [Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.Int.toNatChecked,
      BitVec.setWidth_eq_extractLsb' (by decide : 32 ≤ 64)]
  · have eq : n = 31 := by omega
    subst n
    rcases AddSubImm.bit1_cases sf with rfl | rfl <;> rfl

open IsaWitness.Std.Forms.Branch.Compare (target)

theorem program_reads (iszero : Bool) (sf : BitVec 1) (rt : BitVec 5) (imm : BitVec 19) :
    (program iszero sf rt imm).Reads reads := by
  apply testRegs_reads
  · intro r t h
    unfold operand gprValue
    split
    · rename_i ht
      exact congrArg (fun v : BitVec 64 => IsZero (v.setWidth (size sf)) == iszero)
        (agree_gpr h ⟨rt.toNat, ht⟩ (List.mem_append_right _ (List.mem_map_of_mem (by simp))))
    · rfl
  · apply Prog.Reads.peek
    · intro r t h
      exact congrArg (fun pc => pc + sign_extend (imm +++ 0#2) 64) (agree_PC h (by decide))
    · intro addr
      exact branchProg_reads
        (fun l hm => List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ hm))) addr _ _
  · apply testRegs_reads
    · intro r r' h
      exact featureAt_congr (agree_features h (by decide)) _
    · exact .choose (fun _ => .call (fun _ _ _ => rfl) (fun _ => .done))
    · exact .done

theorem execute_run (iszero : Bool) (sf : BitVec 1) (rt : BitVec 5) (imm : BitVec 19) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    execute_aarch64_instrs_branch_conditional_compare (size sf) iszero (sign_extend (imm +++ 0#2) 64)
      rt.toNat s = (program iszero sf rt imm).run s := by
  have hn := rt.isLt
  have hop := operand_run sf rt.toNat s hn
  simp only [execute_aarch64_instrs_branch_conditional_compare, bind, EStateM.bind, hop,
    program, testRegs, Prog.run_test, Prog.run_peek, Cond.notTaken_run]
  cases hc : IsZero (operand sf rt.toNat s.regs) == iszero <;>
    simp [hc, PC_read, EStateM.bind, PreSail.readReg_apply, target, branchProg_run _ _ _ _ cfg]


end IsaWitness.Std.Forms.Branch.Compare
