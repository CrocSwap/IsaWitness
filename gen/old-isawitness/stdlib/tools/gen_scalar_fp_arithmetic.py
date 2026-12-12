#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
"""Preserve the Sail scalar FP control paths and certify each actual rounding input."""
from argparse import ArgumentParser
import re

from gen_reg_data import HEADER, STD
from gen_scalar_fp_special import body_of, promote

from module_header import module_renderer

lean_module_source = module_renderer(
    "falseOf", "falseOrLeft", "falseOrRight", "finiteKind", "fpAddBody", "fpAddPrefix",
    "fpDivBody", "fpDivPrefix", "fpMulAddBody", "fpMulAddPrefix", "fpMulBody", "fpMulPrefix",
    "fpSubBody", "fpSubPrefix", "fpTypePure", "noInfinityOpposite", "noInfinitySame",
    "notTruth", "notZeroKind",
    helper_scope="Arithmetic", scoped_helpers=('fpTypePure',),
)

FORMS = (
    ("M1091", "FPAdd__1", "add", False, 2),
    ("M1093", "FPSub__1", "sub", False, 2),
    ("M1122", "FPMul", "mul", True, 2),
    ("M1122", "FPDiv", "div", True, 2),
    ("M1091", "FPMulAdd__1", "mulAdd", False, 3),
)


def add_operand_invariant(match):
    ind, tmp, fn, operand, args = match.groups()
    paired = "WithExceptions" if fn == "FPUnpack__1" else ""
    return (
        f"{ind}let {tmp}_checked ← Effects.refineResult (unpack{paired} fmt {operand} {args})\n"
        f"{ind}  (unpack{paired}_returns fmt {operand} {args})\n"
        f"{ind}let {tmp} := {tmp}_checked.val"
    )


def add_nan_invariant(match, plain, count):
    ind, tmp, args = match.groups()
    if plain:
        args += " true"
    fn = "processNaNs3" if count == 3 else "processNaNs"
    return (
        f"{ind}let {tmp}_checked ← Effects.refineResult ({fn} fmt {args})\n"
        f"{ind}  ({fn}_returns fmt {args})\n"
        f"{ind}let {tmp} := {tmp}_checked.val"
    )


def project_tuples(body):
    body = re.sub(
        r"^( +)let \(tup__0, tup__1, tup__2\) := \((w__\d+) : \(FPType × \(BitVec 1\) × real\)\)\n"
        r" +let (type[12A]) : FPType := tup__0\n +let (sign[12A]) : \(BitVec 1\) := tup__1\n"
        r" +let (value[12A]_name) : real := tup__2",
        r"\1let \3 := \2.1\n\1let \4 := \2.2.1\n\1let \5 := \2.2.2", body, flags=re.M)
    body = re.sub(
        r"^( +)let \(tup__0, tup__1\) := \((w__\d+) : \(Bool × \(BitVec fmt.bits\)\)\)\n"
        r" +let done : Bool := tup__0\n +let result : \(BitVec fmt.bits\) := tup__1",
        r"\1let done := \2.1\n\1let result := \2.2", body, flags=re.M)
    return body


def primal(body, op, plain, count):
    body = re.sub(r"\(undefined_real_at \(← occLabel (\d+)\) \(\)\)",
                  r"(Effects.sample \1 (Undef.real : Undef real) (undef_pure Undef.real trivial))",
                  body)
    body = promote(body)
    body = body.replace("fpTypePure) ) : Effects FPType", "fpTypePure) ) : Effects ModelGen.«FPType».ty")
    body = re.sub(
        r"^( +)let (w__\d+) ← \(\( do \((FPUnpack(?:__1)?) (op[12]|addend) (fpcr(?: fpexc)?)\) \) : Effects \(FPType × \(BitVec 1\) × real\) \)",
        add_operand_invariant, body, flags=re.M)
    body = re.sub(
        r"^( +)let (w__\d+) ← \(\( do \(FPProcessNaNs(?:3)?(?:__1)? ([^)]+)\) \) : Effects\s+\(Bool × \(BitVec fmt.bits\)\) \)",
        lambda m: add_nan_invariant(m, plain, count), body, flags=re.M)
    body = project_tuples(body)
    body = re.sub(r"let rounding ← \(\( do \(FPRoundingMode fpcr\) \) : Effects FPRounding \)",
                  "let rounding : FPRounding := ScalarFP.rounding fpcr", body)
    body = body.replace("(FPProcessDenorms type1 type2 fmt.bits fpcr)",
                        "(processDenorms fmt type1 type2 fpcr)")
    body = body.replace("(FPProcessDenorms3 typeA type1 type2 fmt.bits fpcr)",
                        "(processDenorms3 fmt typeA type1 type2 fpcr)")
    body = re.sub(r"\(FPInfinity (.*?)\s+fmt.bits\)", r"(pure (infinity fmt \1) : Effects (BitVec fmt.bits))", body)
    body = re.sub(r"\(FPZero (.*?)\s+fmt.bits\)", r"(pure (zero fmt \1) : Effects (BitVec fmt.bits))", body, flags=re.S)
    body = body.replace("if ((! done) : Bool)", "if unfinished : (!done) = true")
    body = body.replace("if ((eq_real result_value (0)) : Bool)", "if resultZero : eq_real result_value 0 = true")
    body, positive = re.subn(
        r"if \(\(\((inf1|infA) && \(sign(1|A) == 0#1\)\) \|\| \((inf2|infP) && \(sign(2|P) == ([01])#1\)\)\)\s*:\s*Bool\)",
        r"if positiveInfinity : (((\1 && (sign\2 == 0#1)) || (\3 && (sign\4 == \5#1))) : Bool) = true",
        body)
    body, negative = re.subn(
        r"if \(\(\((inf1|infA) && \(sign(1|A) == 1#1\)\) \|\| \((inf2|infP) && \(sign(2|P) == ([01])#1\)\)\)\s*:\s*Bool\)",
        r"if negativeInfinity : (((\1 && (sign\2 == 1#1)) || (\3 && (sign\4 == \5#1))) : Bool) = true",
        body)
    assert positive == negative == (0 if plain else 1), (op, positive, negative)
    if op == "mul":
        body = body.replace("if ((inf1 || inf2) : Bool)", "if infinityOperands : (inf1 || inf2) = true")
        body = body.replace("if ((zero1 || zero2) : Bool)", "if zeroOperands : (zero1 || zero2) = true")
    if op == "div":
        body = body.replace("if ((inf1 || zero2) : Bool)", "if lhsInfOrRhsZero : (inf1 || zero2) = true")
        body = body.replace("if ((zero1 || inf2) : Bool)", "if lhsZeroOrRhsInf : (zero1 || inf2) = true")
    body = replace_round(body, op, plain, count)
    assert len(re.findall(r"_checked ←", body)) == count + 1
    assert not re.search(r"\b(?:FPUnpack(?:__1)?|FPProcessNaNs(?:3)?(?:__1)?|FPRoundingMode|FPInfinity|FPZero|FPRound(?:__2)?|occLabel|SailM)\b", body)
    return body


def replace_round(body, op, plain, count):
    anchor = re.search(r" +\(\(Sail.BitVec.castWidth \) <\$> \(FPRound(?:__2)?\s+", body)
    assert anchor
    indent = anchor[0].split("((", 1)[0]
    operands = ("A", "1", "2") if count == 3 else ("1", "2")
    lines = [
        f"have noNaNs := w__{count}_checked.property (notTruth unfinished)",
    ]
    if op in {"add", "sub"}:
        pair = "opposite" if op == "sub" else "same"
        lines.append(f"have noInfinities := noInfinity{pair.capitalize()} inf1 inf2 sign1 sign2 positiveInfinity negativeInfinity")
        inf_proofs = ("noInfinities.1", "noInfinities.2")
    elif op == "mulAdd":
        lines.append("have noInfinities := noInfinitySame infA infP signA signP positiveInfinity negativeInfinity")
        inf_proofs = ("noInfinities.1", "(falseOrLeft noInfinities.2)", "(falseOrRight noInfinities.2)")
    elif op == "mul":
        inf_proofs = ("(falseOrLeft infinityOperands)", "(falseOrRight infinityOperands)")
    else:
        inf_proofs = ("(falseOrLeft lhsInfOrRhsZero)", "(falseOrRight lhsZeroOrRhsInf)")
    nan_proofs = ("noNaNs.1", "noNaNs.2.1", "noNaNs.2.2") if count == 3 else ("noNaNs.1", "noNaNs.2")
    for operand, inf, nan in zip(operands, inf_proofs, nan_proofs):
        lines.append(f"have finite{operand} := finiteKind type{operand} {nan} {inf}")
    bounds = [f"(w__{idx}_checked.property.1 finite{operand})" for idx, operand in enumerate(operands)]
    if op == "mul":
        zero_proofs = ("(falseOrLeft zeroOperands)", "(falseOrRight zeroOperands)")
    elif op == "div":
        zero_proofs = ("(falseOrLeft lhsZeroOrRhsInf)", "(falseOrRight lhsInfOrRhsZero)")
    if plain:
        for idx, (operand, h) in enumerate(zip(operands, zero_proofs)):
            bounds.append(f"(w__{idx}_checked.property.2 finite{operand} (notZeroKind {h}))")
    else:
        bounds.append("(falseOf resultZero)")
    mode = "(ScalarFP.rounding fpcr)" if plain else "rounding"
    fp_exception = "true" if plain else "fpexc"
    value = "(mult_real value1_name value2_name)" if op == "mul" else (
        "(div_real value1_name value2_name)" if op == "div" else "result_value")
    lines += [f"have roundInput := RoundInput.{op} {' '.join(bounds)}",
              f"round fmt {value} roundInput (Sail.BitVec.updateSubrange fpcr 26 26 0#1) {mode} {fp_exception}"]
    stop = body.index("fmt.bits", anchor.end()) + len("fmt.bits")
    return body[:anchor.start()] + "\n".join(indent + line for line in lines) + body[stop + 2:]


def split_prefix(body, marker):
    boundary = body.index(marker)
    return body[:boundary].rstrip(), body[boundary:]


def arithmetic_form(module, source, op, plain, count):
    raw = body_of(module, source)
    raw_marker = "  let rounding ←" if op in {"add", "sub"} else "  let w__0 ←"
    typed_marker = "  let rounding :" if op in {"add", "sub"} else "  let w__0_checked ←"
    source_prefix, source_main = split_prefix(raw, raw_marker)
    prefix, main = split_prefix(primal(raw, op, plain, count), typed_marker)
    source_prefix = source_prefix.replace("BitVec k_N", "BitVec fmt.bits")
    source_main = source_main.replace("BitVec k_N", "BitVec fmt.bits")
    source_main = re.sub(r"\(Sail.BitVec.length\s+result\)", "fmt.bits", source_main)
    source_main = project_tuples(source_main)
    title = "fp" + op[0].upper() + op[1:]
    fpexc_binder = "" if plain else " (fpexc : Bool)"
    fpexc_arg = "" if plain else " fpexc"
    operands = "addend op1 op2" if count == 3 else "op1 op2"
    return f"""private noncomputable def {title}Prefix (fmt : Format) (next : Effects (BitVec fmt.bits)) :
    Effects (BitVec fmt.bits) := do
{prefix}
  next

private noncomputable def {title}PrefixModel (fmt : Format) (op2 : BitVec fmt.bits)
    (next : SailM (BitVec fmt.bits)) : SailM (BitVec fmt.bits) := do
{source_prefix}
  next

private noncomputable def {title}Body (fmt : Format)
    ({operands} : BitVec fmt.bits) (fpcr : BitVec 64){fpexc_binder} : Effects (BitVec fmt.bits) := do
{main}

private noncomputable def {title}BodyModel (fmt : Format)
    ({operands} : BitVec fmt.bits) (fpcr : BitVec 64){fpexc_binder} : SailM (BitVec fmt.bits) := do
{source_main}

noncomputable def {title} (fmt : Format)
    ({operands} : BitVec fmt.bits) (fpcr : BitVec 64){fpexc_binder} : Effects (BitVec fmt.bits) :=
  {title}Prefix fmt ({title}Body fmt {operands} fpcr{fpexc_arg})

private theorem {title}Source (fmt : Format)
    ({operands} : BitVec fmt.bits) (fpcr : BitVec 64){fpexc_binder} :
    {source} (real := real) {operands} fpcr{fpexc_arg} =
      {title}PrefixModel fmt op2 ({title}BodyModel fmt {operands} fpcr{fpexc_arg}) := rfl

private theorem {title}Prefix_sail (fmt : Format) (op2 : BitVec fmt.bits)
    (next : Effects (BitVec fmt.bits)) :
    ({title}Prefix fmt next).sail = {title}PrefixModel fmt op2 next.sail := by
  cases fmt <;>
    simp (config := {{decide := true}}) only [{title}Prefix, {title}PrefixModel,
      Effects.sail_bind_effect, Effects.sail_map_effect, Effects.sail_sample, scalar_sampleKind,
      Undef.run, Format.bits, Sail.BitVec.length, Sail.BitVec.castWidth_eq,
      ArmFull.assert, PreSail.assert, Bool.true_eq, ↓reduceIte,
      map_eq_pure_bind, bind_assoc, pure_bind, bind_pure] <;> rfl
"""


def body_proof(source, op, plain, count):
    title = "fp" + op[0].upper() + op[1:]
    operands = ("addend", "op1", "op2") if count == 3 else ("op1", "op2")
    allOperands = " ".join(operands)
    real_names = ("addendValue", "firstOperand", "secondOperand") if count == 3 else ("firstOperand", "secondOperand")
    option = " " if plain else " fpexc"
    suffix = "" if plain else " (fpexc : Bool)"
    modelUnpack = "FPUnpack" if plain else "FPUnpack__1"
    unpack = "unpack" if plain else "unpackWithExceptions"
    nanArgs = " ".join(f"{n}.val.1" for n in real_names) + f" {allOperands} fpcr"
    modelNaN = "FPProcessNaNs3__1" if count == 3 else ("FPProcessNaNs" if plain else "FPProcessNaNs__1")
    nan = "processNaNs3" if count == 3 else "processNaNs"
    proof = [f"  unfold {title}Body {title}BodyModel"]
    if op in {"add", "sub"}:
        proof += ["  conv =>", "    rhs", "    rw [rounding_model, pure_bind]"]
    for operand, name in zip(operands, real_names):
        args = f"fmt {operand} fpcr{option}".rstrip()
        modelArgs = f"{operand} fpcr{option}".rstrip()
        proof += [f"  refine alignRefinedBind ({unpack} {args})",
                  f"    ({unpack}_returns {args}) ({modelUnpack} {modelArgs})",
                  f"    ({unpack}_sail {args}) ?_", f"  intro {name}"]
    if op == "mulAdd":
        proof += ["  conv =>", "    rhs", "    rw [rounding_model, pure_bind]"]
    round_lemma = "round_default_mode_sail" if plain else "round_mode_sail"
    nanArgsTyped = f"{nanArgs} {'true' if plain else 'fpexc'}"
    modelArgs = f"{nanArgs}{option}".rstrip()
    proof += [f"  refine alignRefinedBind ({nan} fmt {nanArgsTyped})",
              f"    ({nan}_returns fmt {nanArgsTyped}) ({modelNaN} {modelArgs})",
              f"    ({nan}_sail fmt {nanArgsTyped}) ?_", "  intro selected"]
    prefix = "\n".join(proof)
    alternate = "" if count != 3 else """  all_goals
    try
      simp only [Effects.alternateModel, bind_assoc]
      congr 1
      funext supported
      cases supported <;>
        simp only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte, pure_bind, bind_assoc, Bool.false_and]
"""
    return f"""private theorem {title}Body_sail (fmt : Format)
    ({allOperands} : BitVec fmt.bits) (fpcr : BitVec 64){suffix} :
    ({title}Body (real := real) fmt {allOperands} fpcr{option.rstrip()}).sail =
      {title}BodyModel fmt {allOperands} fpcr{option.rstrip()} := by
{prefix}
  rcases selected with ⟨⟨done, bits⟩, notNaNs⟩
  cases done <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq, dite_true, dite_false,
      ite_true, ite_false, ↓reduceIte, Effects.sail_bind_effect, Effects.sail_map_effect, Effects.sail_if, sail_dif, pure_sail,
      Effects.sail_signal, Effects.sail_alternateFP, processDenorms_sail, processDenorms3_sail,
      defaultNaN_sail, infinity_model, zero_model, {round_lemma},
      Sail.BitVec.castWidth_eq, map_eq_pure_bind, bind_assoc, pure_bind, bind_pure]
{alternate}  all_goals
    repeat' (first
      | rfl
      | (split <;> rename_i branch <;> try simp only [branch, dite_eq_left, dite_eq_right,
          ↓reduceIte, Effects.sail_bind_effect, Effects.sail_map_effect, Effects.sail_if,
          pure_sail, {round_lemma}, Sail.BitVec.castWidth_eq,
          bind_assoc, pure_bind]))

theorem {title}_sail (fmt : Format) ({allOperands} : BitVec fmt.bits) (fpcr : BitVec 64){suffix} :
    ({title} (real := real) fmt {allOperands} fpcr{option.rstrip()}).sail =
      {source} {allOperands} fpcr{option.rstrip()} := by
  rw [{title}, {title}Prefix_sail fmt op2, {title}Body_sail, {title}Source]

#print axioms {title}_sail
"""


def generate():
    programs = "\n".join(arithmetic_form(*form) for form in FORMS)
    proofs = "\n".join(body_proof(*form[1:]) for form in FORMS)
    return f"""{HEADER}
import IsaWitness.Std.Forms.ScalarFP.Round
import IsaWitness.Std.Forms.ScalarFP.Special
import IsaWitness.Std.Forms.ScalarFP.UnpackBounds
import IsaWitness.Std.Forms.ScalarFP.ArithmeticBounds

/-! Exact scalar FP arithmetic programs. Generated by tools/gen_scalar_fp_arithmetic.py. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open FPType FPExc FPRounding
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.ScalarFP

variable {{real : Type}} [SailReal real] [SailReal.Laws real]

private theorem fpTypePure : (Undef.model .«FPType»).Pure := by
  intro label s
  exact ⟨_, rfl⟩

private theorem notTruth {{b : Bool}} (h : (!b) = true) : b = false := by
  cases b <;> simp_all

private theorem falseOf {{b : Bool}} (h : b ≠ true) : b = false := by
  cases b <;> simp_all

private theorem finiteKind (kind : FPType) (notNaN : ¬ IsNaN kind)
    (notInf : (kind == FPType_Infinity) ≠ true) : finiteType kind := by
  cases kind with
  | FPType_Zero => exact Or.inl rfl
  | FPType_Denormal => exact Or.inr (Or.inl rfl)
  | FPType_Nonzero => exact Or.inr (Or.inr rfl)
  | FPType_Infinity => exact False.elim (notInf rfl)
  | FPType_QNaN => exact False.elim (notNaN (Or.inr rfl))
  | FPType_SNaN => exact False.elim (notNaN (Or.inl rfl))

private theorem notZeroKind {{kind : FPType}} (notZero : (kind == FPType_Zero) ≠ true) :
    kind ≠ FPType_Zero := by
  intro eq
  subst kind
  exact notZero rfl

private theorem falseOrLeft {{a b : Bool}} (h : (a || b) ≠ true) : a ≠ true := by
  intro yes
  exact h (by rw [yes]; rfl)

private theorem falseOrRight {{a b : Bool}} (h : (a || b) ≠ true) : b ≠ true := by
  intro yes
  exact h (by rw [yes, Bool.or_true])

private theorem signCases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  have range := x.isLt
  have cases : x.toNat = 0 ∨ x.toNat = 1 := by omega
  exact cases.imp BitVec.eq_of_toNat_eq BitVec.eq_of_toNat_eq

private theorem noInfinitySame (a b : Bool) (signA signB : BitVec 1)
    (positive : ((a && signA == 0#1) || (b && signB == 0#1)) ≠ true)
    (negative : ((a && signA == 1#1) || (b && signB == 1#1)) ≠ true) :
    a ≠ true ∧ b ≠ true := by
  rcases signCases signA with h | h <;> subst signA <;>
    rcases signCases signB with h | h <;> subst signB <;>
      cases a <;> cases b <;> simp_all

private theorem noInfinityOpposite (a b : Bool) (signA signB : BitVec 1)
    (positive : ((a && signA == 0#1) || (b && signB == 1#1)) ≠ true)
    (negative : ((a && signA == 1#1) || (b && signB == 0#1)) ≠ true) :
    a ≠ true ∧ b ≠ true := by
  rcases signCases signA with h | h <;> subst signA <;>
    rcases signCases signB with h | h <;> subst signB <;>
      cases a <;> cases b <;> simp_all

private theorem pure_sail {{α : Type}} (a : α) :
    (pure a : Effects α).sail = (pure a : SailM α) := rfl

private theorem sail_dif {{α : Type}} (p : Prop) [Decidable p]
    (yes : p → Effects α) (no : ¬ p → Effects α) :
    (if h : p then yes h else no h).sail = if h : p then (yes h).sail else (no h).sail := by
  split <;> simp_all only [dite_eq_left, dite_eq_right]

private theorem scalar_sampleKind (site : Nat) (recorded : site ∈ arithmeticChoiceSites) :
    (Effects.sample site (Undef.model .«FPType») fpTypePure recorded).sail =
      (do let label ← occLabel site; undefined_FPType label ()) :=
  Effects.sail_sample site (Undef.model .«FPType») fpTypePure recorded

private theorem sail_bind_congr {{α β : Type}} (m : SailM α) {{f g : α → SailM β}}
    (same : ∀ a, f a = g a) : (m >>= f) = (m >>= g) :=
  congrArg (m >>= ·) (funext same)

private theorem infinity_model (fmt : Format) (sign : BitVec 1) :
    FPInfinity sign fmt.bits = (pure (infinity fmt sign) : SailM _) :=
  funext (infinity_run fmt sign)

private theorem zero_model (fmt : Format) (sign : BitVec 1) :
    FPZero sign fmt.bits = (pure (zero fmt sign) : SailM _) :=
  funext (zero_run fmt sign)

private theorem alignEffectBind {{α β : Type}} (m : Effects α) (model : SailM α)
    {{k : α → Effects β}} {{other : α → SailM β}}
    (before : m.sail = model) (after : ∀ a, (k a).sail = other a) :
    (m >>= k).sail = (model >>= other) := by
  rw [Effects.sail_bind_effect, before, funext after]

private theorem alignRefinedBind {{α β : Type}} {{p : α → Prop}}
    (m : Effects α) (valid : m.Returns p) (model : SailM α)
    {{k : {{a : α // p a}} → Effects β}} {{other : α → SailM β}}
    (before : m.sail = model) (after : ∀ a, (k a).sail = other a.val) :
    (m.refineResult valid >>= k).sail = (model >>= other) := by
  rw [Effects.sail_bind_effect, Effects.sail_refineResult_bind m valid _ other after, before]

{programs}

{proofs}

theorem fpAdd_default_sail (fmt : Format) (a b : BitVec fmt.bits) (fpcr : BitVec 64) :
    (fpAdd (real := real) fmt a b fpcr true).sail = FPAdd a b fpcr := by
  simpa only [FPAdd] using fpAdd_sail (real := real) fmt a b fpcr true

theorem fpSub_default_sail (fmt : Format) (a b : BitVec fmt.bits) (fpcr : BitVec 64) :
    (fpSub (real := real) fmt a b fpcr true).sail = FPSub a b fpcr := by
  simpa only [FPSub] using fpSub_sail (real := real) fmt a b fpcr true

theorem fpMulAdd_default_sail (fmt : Format) (a b c : BitVec fmt.bits) (fpcr : BitVec 64) :
    (fpMulAdd (real := real) fmt a b c fpcr true).sail = FPMulAdd a b c fpcr := by
  simpa only [FPMulAdd] using fpMulAdd_sail (real := real) fmt a b c fpcr true

end IsaWitness.Std.Forms.ScalarFP
"""

def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    path = STD / "Forms/ScalarFP/Arithmetic.lean"
    source = generate()
    source = lean_module_source(source)
    if args.check:
        assert path.read_text() == source
    else:
        path.write_text(source)


if __name__ == "__main__":
    main()
