/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Base.Decode.FixedBits
public import IsaWitness.Std.Forms.System.Core
public import IsaWitness.Std.Kit.FeatureProgram
public import IsaWitness.Std.Kit.UserView.EffectsAuto
public import IsaWitness.Std.Forms.System.Csdb.Defs
import all IsaWitness.Std.Forms.System.Csdb.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.UserView
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096

namespace IsaWitness.Std.Forms.System
namespace Csdb

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  change 0xd503229f#32 &&& 0xffffffff#32 = 0xd503229f#32
  decide

theorem encode_inj : Function.Injective encode := fun _ _ _ => Subsingleton.elim _ _

theorem encode_onto (word : BitVec 32) (h : word &&& form.mask = form.value) :
    ∃ x, encode x = word := by
  change word &&& BitVec.allOnes 32 = 0xd503229f#32 at h
  refine ⟨(), ?_⟩
  simpa only [encode, BitVec.and_allOnes] using h.symm

private theorem binding (x : Fields) :
    Binding (encode x) 100 (decode_csdb_aarch64_instrs_system_hints 4#3 2#4) := by
  constructor
  intro real _ pc s ready
  change (__DecodeA64 (real := real) pc 0xd503229f#32 : SailM Unit) s = _
  rw [__DecodeA64]
  simp (config := {decide := true}) only [Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb,
    Sail.BitVec.slice, BitVec.extractLsb, BitVec.reduceBEq,
    Nat.reduceSub, Nat.reduceAdd, Nat.reduceMod, Bool.and_true, Bool.and_false, Bool.true_and,
    Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
  rw [__DecodeA64_BranchExcSys]
  simp (config := {decide := true}) only [Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb,
    Sail.BitVec.slice, Sail.BitVec.access, Sail.BitVec.join1, BitVec.extractLsb,
    BitVec.reduceBEq, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMod, Bool.and_true, Bool.and_false,
    Bool.true_and, Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, pure, EStateM.pure,
    pure_bind, EStateM.bind, bind, PreSail.readReg_apply, PreSail.writeReg_apply, ready]
  all_goals rfl

private theorem exec_eq :
    BtiStep.ExecEq (fun _ => execute_aarch64_instrs_system_hints .SystemHintOp_CSDB) exec := by
  intro x s _
  exact (System.callBody_run (fun _ => Call.userSys (.hint .SystemHintOp_CSDB)) x s).symm

private theorem decode_eq :
    BtiStep.DecodeEq encode (fun _ => execute_aarch64_instrs_system_hints .SystemHintOp_CSDB) form.seeIndex [4014] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s ready]
  have word : BitVec.setWidth 7 (2#4 +++ 4#3) = 20#7 := rfl
  simp (config := {decide := true}) only [decode_csdb_aarch64_instrs_system_hints, undefined_SystemHintOp,
    internal_pick_at, PreSail.internal_pick_at, occLabel_run, PreSail.chooseAt,
    bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
    word, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]
  rfl

noncomputable def spec : FormSpec form :=
  BtiStep.spec exec [4014] encode encode_mask encode_inj
    (fun w h _ => encode_onto w h) (by decide) rfl

theorem step : StepTheorem spec := BtiStep.spec_step decode_eq exec_eq

noncomputable def effects : FormEffects spec where
  writes := [.bInt Bank_Int.SEE]
  writes_ok := by effects_cases
  calls := [.branchTargetException, .userSys]
  calls_ok := by effects_cases
  choices := []
  choices_ok := by effects_cases
  raises := true
  raises_ok impossible := Bool.noConfusion impossible

noncomputable def witness : FormWitness form := ⟨spec, step, effects⟩

#isaw_lint spec

end Csdb
end IsaWitness.Std.Forms.System
end
