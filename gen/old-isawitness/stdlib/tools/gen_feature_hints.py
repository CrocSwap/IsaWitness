#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
"""Generate fixed-word HINT forms that condition completion on a feature."""

from argparse import ArgumentParser
from pathlib import Path

from gen_reg_data import HEADER, STD, inventory
from gen_fixed_hints import source as fixed_hint_source

FORMS = (
    ("Chkfeat", 4012, "FEAT_CHK", "feature_run", None, True),
    ("Esb", 4016, "FEAT_RAS", "HaveRASExt", None, True),
    ("Clrbhb", 4013, "FEAT_CLRBHB", "HaveFeatCLRBHB", None, False),
    ("Dgh", 4015, "FEAT_DGH", "HaveDGHExt", None, False),
    ("Psb", 4020, "FEAT_SPE", "HaveStatisticalProfiling", 104, False),
    ("Tsb", 4023, "FEAT_TRF", "HaveSelfHostedTrace", 104, False),
)

PRELUDE = """
module
public import IsaWitness.Std.Decode.FixedBits
public import IsaWitness.Std.Forms.System.Core
public import IsaWitness.Std.Kit.FeatureGate
public import IsaWitness.Std.Kit.ReadyBtiStep
public import IsaWitness.Std.UserView.EffectsAuto

@[expose] public section

/-! Fixed-word HINT forms with feature-gated completion. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.UserView
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096

namespace IsaWitness.Std.Forms.System

namespace FeatureHints

noncomputable def execute : Option SystemHintOp → SailM Unit
  | none => pure ()
  | some op => execute_aarch64_instrs_system_hints op

def completion : Option SystemHintOp → Prog
  | none => .done
  | some op => .call (fun _ => .userSys (.hint op)) (fun _ => .done)

noncomputable def model (f : Feature) (op : Option SystemHintOp) (_ : Unit) : SailM Unit :=
  FeatureGate.guard f (execute op) (EndOfInstruction ())

def exec (f : Feature) (op : Option SystemHintOp) : BtiStep.ExecSpec Unit where
  prog _ := .test (fun s => featureAt s.regs f) (completion op) (.raise (fun _ => .Error_ExceptionTaken ()))
  reads := .field .FeatureImpl :: BtiStep.btiReads
  prog_reads _ := .test (fun _ _ h => FeatureGate.feature_agree f h (List.Mem.head _))
    (by cases op; exact .done; exact .call (fun _ _ _ => rfl) (fun _ => .done))
    (.raise (fun _ _ _ => rfl))
  bti_reads _ h := List.mem_cons_of_mem _ h

theorem exec_eq (f : Feature) (op : Option SystemHintOp) : BtiStep.ExecEq (model f op) (exec f op) := by
  intro x s _
  cases hf : featureAt s.regs f <;>
    simp only [model, FeatureGate.guard, exec, Prog.run_test, hf, Bool.false_eq_true, ↓reduceIte,
      Prog.run_raise]
  · rfl
  · cases op with
    | none => rfl
    | some op => exact (System.callBody_run (fun _ => Call.userSys (.hint op)) x s).symm

end FeatureHints
"""


def fixed_prefix(name, site, floor):
    original = fixed_hint_source(name, site, False) if floor is not None else None
    if original is not None:
        return original[:original.index("\ndef exec")]
    form = f"{name.lower()}_aarch64_instrs_system_hints"
    decoder = f"decode_{form}"
    mask, word, see = inventory(form)
    assert mask == 0xffffffff
    op2, crm = (word >> 5) & 7, (word >> 8) & 15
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

private theorem binding (x : Fields) : Binding (encode x) {see} ({decoder} {op2}#3 {crm}#4) := by
  constructor
  intro real _ pc s ready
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
    pure_bind, EStateM.bind, bind, PreSail.readReg_apply, PreSail.writeReg_apply, ready]
  all_goals rfl
"""


def emit(name, site, feat, query, floor, typed_call):
    form = f"{name.lower()}_aarch64_instrs_system_hints"
    _, word, see = inventory(form, floor=floor)
    op2, crm = (word >> 5) & 7, (word >> 8) & 15
    lower = "" if floor is None else f"""  have skipped : (Register.SEE.get s.regs <b {floor}) = false :=
    decide_eq_false (Int.not_lt.mpr (ready.seeGe {floor} rfl))
"""
    arg = "" if floor is None else "skipped "
    kit = "BtiStep" if floor is None else "RangedBtiStep"
    floor_arg = "" if floor is None else f"{floor} "
    op = f"(some .SystemHintOp_{name.upper()})" if typed_call else "none"
    writes = "userLocs ++ [.bInt Bank_Int.SEE]" if typed_call else "[.bInt Bank_Int.SEE]"
    calls = "[.branchTargetException, .userSys]" if typed_call else "[.branchTargetException]"
    step = "FeatureGate.step" if floor is None else "RangedBtiStep.spec_step"
    return fixed_prefix(name, site, floor) + f"""
theorem decode_eq : RangedBtiStep.DecodeEq encode (FeatureHints.model .{feat} {op}) form [{site}] := by
  intro real _ x pc s ready
{lower}  rw [(binding x).dispatch real pc s {arg}(BtiStep.ready_see form s ready)]
  let pre : State := {{ s with regs := Register.SEE.set {see} s.regs }}
  let t := bumpState {site} pre
  change decode_{form} {op2}#3 {crm}#4 pre =
    EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => FeatureHints.model .{feat} {op} x) t
  rw [FeatureHints.model, ← FeatureGate.move_after_end _ t _ _ ready.aarch64 ready.aa64el0]
  have bits : BitVec.setWidth 7 ({crm}#4 +++ {op2}#3) = {(word >> 5) & 127}#7 := rfl
  cases hf : featureAt t.regs .{feat}
  all_goals
    have before : featureAt pre.regs .{feat} = _ := hf
    have after : featureAt (bumpState {site} pre).regs .{feat} = _ := hf
    simp (config := {{decide := true}}) only [decode_{form}, undefined_SystemHintOp,
      internal_pick_at, PreSail.internal_pick_at, occLabel_run, PreSail.chooseAt, bind, EStateM.bind,
      get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, Sail.BitVec.castWidth_eq,
      BitVec.reduceBEq, feature_run, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, {query}, bits, hf, before, after]
    unfold t at *
    cases heod : __ArmCertEndOfDecode () (bumpState {site} pre) <;>
      simp only [heod, EStateM.bind, EndOfInstruction, sailThrow, throw, throwThe, MonadExceptOf.throw,
        EStateM.throw] <;> rfl

noncomputable def spec : FormSpec form :=
  {kit}.spec (FeatureHints.exec .{feat} {op}) [{site}] encode encode_mask encode_inj
    (fun w h _ => encode_onto w h) {floor_arg}(by decide) rfl

theorem step : StepTheorem spec := {step} decode_eq (FeatureHints.exec_eq _ _)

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
#print axioms witness

end {name}
"""


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=STD / "Forms/System/FeatureHints.lean")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    source = HEADER + PRELUDE + "".join(emit(*form) for form in FORMS) + "\nend IsaWitness.Std.Forms.System\n"
    if args.check:
        assert args.output.read_text() == source, args.output
    else:
        args.output.write_text(source)


if __name__ == "__main__":
    main()
