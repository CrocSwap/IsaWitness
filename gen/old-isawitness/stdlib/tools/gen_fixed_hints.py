#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
"""Generate the exact fixed-word HINT retry form witnesses."""
from argparse import ArgumentParser

from gen_reg_data import HEADER, STD, inventory

HINTS = (
    ("Nop", 4019, False),
    ("Yield", 4026, False),
    ("Sev", 4021, False),
    ("Sevl", 4022, True),
    ("Wfe", 4024, True),
    ("Wfi", 4025, True),
)


def source(name, site, effect):
    form = f"{name.lower()}_aarch64_instrs_system_hints"
    model = f"decode_{form}"
    mask, word, see = inventory(form, floor=104)
    op2, crm = (word >> 5) & 7, (word >> 8) & 15
    binding = f"""private theorem binding (x : Fields) :
    RangedBinding (encode x) 104 {see} ({model} {op2}#3 {crm}#4) := by
  constructor
  intro real _ pc s skipEarlier ready
  change (__DecodeA64 (real := real) pc {word:#x}#32 : SailM Unit) s = _
  rw [__DecodeA64]
  simp (config := {{decide := true}}) only [Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb,
    Sail.BitVec.slice, BitVec.extractLsb, BitVec.reduceBEq,
    Nat.reduceSub, Nat.reduceAdd, Nat.reduceMod, Bool.and_true, Bool.and_false, Bool.true_and,
    Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
  rw [__DecodeA64_BranchExcSys]
  simp (config := {{decide := true}}) only [Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb,
    Sail.BitVec.slice, Sail.BitVec.access, Sail.BitVec.join1, BitVec.extractLsb,
    BitVec.reduceBEq, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMod, Bool.and_true, Bool.and_false,
    Bool.true_and, Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, pure, EStateM.pure,
    pure_bind, EStateM.bind, bind, PreSail.readReg_apply, PreSail.writeReg_apply, skipEarlier, ready]
  all_goals rfl
"""
    op = ".SystemHintOp_" + name.upper()
    op2, crm = (word >> 5) & 7, (word >> 8) & 15
    byte = (word >> 5) & 127
    exec_def = f"System.callBody (fun _ => .userSys (.hint {op}))" if effect else """{
  prog := fun _ => .done
  reads := BtiStep.btiReads
  prog_reads := fun _ => .done
  bti_reads := fun _ h => h }"""
    exec_proof = f"""  intro x s _
  exact (System.callBody_run (fun _ => Call.userSys (.hint {op})) x s).symm""" if effect else """  intro _ _ _
  rfl"""
    writes = "userLocs ++ [.bInt Bank_Int.SEE]" if effect else "[.bInt Bank_Int.SEE]"
    calls = "[.branchTargetException, .userSys]" if effect else "[.branchTargetException]"
    return f"""namespace {name}

abbrev form : Form := .«{form}»
abbrev Fields := Unit

def encode (_ : Fields) : BitVec 32 := {word:#x}#32

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  change {word:#x}#32 &&& {mask:#x}#32 = {word:#x}#32
  decide

theorem encode_inj : Function.Injective encode := fun _ _ _ => Subsingleton.elim _ _

theorem encode_onto (word : BitVec 32) (h : word &&& form.mask = form.value) :
    ∃ x, encode x = word := by
  change word &&& BitVec.allOnes 32 = {word:#x}#32 at h
  refine ⟨(), ?_⟩
  simpa only [encode, BitVec.and_allOnes] using h.symm

{binding}
def exec : BtiStep.ExecSpec Unit := {exec_def}

private theorem exec_eq :
    BtiStep.ExecEq (fun _ => execute_aarch64_instrs_system_hints {op}) exec := by
{exec_proof}

private theorem decode_eq :
    RangedBtiStep.DecodeEq encode (fun _ => execute_aarch64_instrs_system_hints {op}) form [{site}] := by
  intro real _ x pc s ready
  have skipped : (Register.SEE.get s.regs <b 104) = false :=
    decide_eq_false (Int.not_lt.mpr (ready.seeGe 104 rfl))
  rw [(binding x).dispatch real pc s skipped (BtiStep.ready_see form s ready)]
  have word : BitVec.setWidth 7 ({crm}#4 +++ {op2}#3) = {byte}#7 := rfl
  simp (config := {{decide := true}}) only [{model}, undefined_SystemHintOp,
    internal_pick_at, PreSail.internal_pick_at, occLabel_run, PreSail.chooseAt,
    bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
    word, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]
  rfl

noncomputable def spec : FormSpec form :=
  RangedBtiStep.spec exec [{site}] encode encode_mask encode_inj
    (fun w h _ => encode_onto w h) 104 (by decide) rfl

theorem step : StepTheorem spec := RangedBtiStep.spec_step decode_eq exec_eq

noncomputable def effects : FormEffects spec where
  writes := {writes}
  writes_ok := by effects_cases
  calls := {calls}
  calls_ok := by effects_cases
  choices := []
  choices_ok := by effects_cases
  raises := true
  raises_ok impossible := Bool.noConfusion impossible

noncomputable def witness : FormWitness form := ⟨spec, step, effects⟩

#isaw_lint spec
#print axioms step

end {name}
"""


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    output = STD / "Forms/System/FixedHints.lean"
    text = f"""{HEADER}
module
public import IsaWitness.Std.Decode.FixedBits
public import IsaWitness.Std.Forms.System.Core
public import IsaWitness.Std.Kit.RangedBtiStep
public import IsaWitness.Std.UserView.EffectsAuto

@[expose] public section

/-! Fixed-word HINT forms on the SEE retry route. Generated by tools/gen_fixed_hints.py. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.UserView
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096

namespace IsaWitness.Std.Forms.System
{''.join(source(*hint) for hint in HINTS)}
end IsaWitness.Std.Forms.System
end
"""
    if args.check:
        if output.read_text() != text:
            raise SystemExit(f"Stale generated file: {output}")
    else:
        output.write_text(text)


if __name__ == '__main__':
    main()
