/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
meta import Lean.Elab.Tactic
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemControlNoME
import all IsaWitness.Std.UserView.Decode.Forms.Internal.Retry

public section

/-! Actual SEE retry routes for the XPACLRI and PACIA/PACIB encodings selected by HINT. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.System

namespace IsaWitness.Std.UserView.Decode

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def hintRetryState (s : State) : State :=
  bumpState 4018 {s with regs := Register.SEE.set Hint.form.seeIndex s.regs}

theorem hintRetryState_eq (s : State) :
    hintRetryState s = bumpState 4018 {s with regs := Register.SEE.set Hint.form.seeIndex s.regs} := by unfold hintRetryState; rfl

private theorem hintRetryState_see (s : State) : Register.SEE.get (hintRetryState s).regs = 104 := rfl

local macro "dispatch_hint_alias" : tactic =>
  `(tactic| (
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
      pure_bind, EStateM.bind, bind, PreSail.readReg_apply, PreSail.writeReg_apply, hintRetryState_see]
    all_goals rfl))

theorem retry_xpaclri {real : Type} [SailReal real] (s : State)
    (running : haltedAt s.regs = false) :
    ExecuteA64 (real := real) (Hint.raw 0#4 7#3) (hintRetryState s) =
      decode_xpac_aarch64_instrs_integer_pac_strip_hint () {hintRetryState s with regs := Register.SEE.set 1033 (hintRetryState s).regs} := by
  rw [executeA64_whenNotHalted _ _ (show haltedAt (hintRetryState s).regs = false from running)]
  change __DecodeA64 (real := real) _ 0xd50320ff#32 _ = _
  dispatch_hint_alias


theorem retry_pacia1716 {real : Type} [SailReal real] (s : State)
    (running : haltedAt s.regs = false) :
    ExecuteA64 (real := real) (Hint.raw 1#4 0#3) (hintRetryState s) =
      decode_pacia_aarch64_instrs_integer_pac_pacia_hint 0#3 1#4 {hintRetryState s with regs := Register.SEE.set 712 (hintRetryState s).regs} := by
  rw [executeA64_whenNotHalted _ _ (show haltedAt (hintRetryState s).regs = false from running)]
  change __DecodeA64 (real := real) _ 0xd503211f#32 _ = _
  dispatch_hint_alias


theorem retry_pacib1716 {real : Type} [SailReal real] (s : State)
    (running : haltedAt s.regs = false) :
    ExecuteA64 (real := real) (Hint.raw 1#4 2#3) (hintRetryState s) =
      decode_pacib_aarch64_instrs_integer_pac_pacib_hint 2#3 1#4 {hintRetryState s with regs := Register.SEE.set 714 (hintRetryState s).regs} := by
  rw [executeA64_whenNotHalted _ _ (show haltedAt (hintRetryState s).regs = false from running)]
  change __DecodeA64 (real := real) _ 0xd503215f#32 _ = _
  dispatch_hint_alias


theorem retry_paciaz {real : Type} [SailReal real] (s : State)
    (running : haltedAt s.regs = false) :
    ExecuteA64 (real := real) (Hint.raw 3#4 0#3) (hintRetryState s) =
      decode_pacia_aarch64_instrs_integer_pac_pacia_hint 0#3 3#4 {hintRetryState s with regs := Register.SEE.set 712 (hintRetryState s).regs} := by
  rw [executeA64_whenNotHalted _ _ (show haltedAt (hintRetryState s).regs = false from running)]
  change __DecodeA64 (real := real) _ 0xd503231f#32 _ = _
  dispatch_hint_alias


theorem retry_paciasp {real : Type} [SailReal real] (s : State)
    (running : haltedAt s.regs = false) :
    ExecuteA64 (real := real) (Hint.raw 3#4 1#3) (hintRetryState s) =
      decode_pacia_aarch64_instrs_integer_pac_pacia_hint 1#3 3#4 {hintRetryState s with regs := Register.SEE.set 712 (hintRetryState s).regs} := by
  rw [executeA64_whenNotHalted _ _ (show haltedAt (hintRetryState s).regs = false from running)]
  change __DecodeA64 (real := real) _ 0xd503233f#32 _ = _
  dispatch_hint_alias


theorem retry_pacibz {real : Type} [SailReal real] (s : State)
    (running : haltedAt s.regs = false) :
    ExecuteA64 (real := real) (Hint.raw 3#4 2#3) (hintRetryState s) =
      decode_pacib_aarch64_instrs_integer_pac_pacib_hint 2#3 3#4 {hintRetryState s with regs := Register.SEE.set 714 (hintRetryState s).regs} := by
  rw [executeA64_whenNotHalted _ _ (show haltedAt (hintRetryState s).regs = false from running)]
  change __DecodeA64 (real := real) _ 0xd503235f#32 _ = _
  dispatch_hint_alias


theorem retry_pacibsp {real : Type} [SailReal real] (s : State)
    (running : haltedAt s.regs = false) :
    ExecuteA64 (real := real) (Hint.raw 3#4 3#3) (hintRetryState s) =
      decode_pacib_aarch64_instrs_integer_pac_pacib_hint 3#3 3#4 {hintRetryState s with regs := Register.SEE.set 714 (hintRetryState s).regs} := by
  rw [executeA64_whenNotHalted _ _ (show haltedAt (hintRetryState s).regs = false from running)]
  change __DecodeA64 (real := real) _ 0xd503237f#32 _ = _
  dispatch_hint_alias


end IsaWitness.Std.UserView.Decode
end
