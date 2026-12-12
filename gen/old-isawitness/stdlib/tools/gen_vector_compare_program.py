#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.

"""Extract the common SIMD integer comparison loop and certify lane packing."""
from argparse import ArgumentParser
from textwrap import dedent

from gen_reg_data import HEADER, MODEL, STD

from module_header import module_renderer

lean_module_source = module_renderer(
    "BitwiseLane", "BitwiseTest", "OrderedLane", "OrderedTest", "ZeroLane", "ZeroTest",
    "testZero",
)


SOURCE = MODEL.with_name("M0965.lean")
EXECUTE = "execute_aarch64_instrs_vector_arithmetic_"
VARIANTS = (
    ("zero", "unary_cmp_int_bulk_sisd"),
    ("bitwise", "binary_uniform_cmp_bitwise_sisd"),
    ("ordered", "binary_uniform_cmp_int_sisd"),
)


def frozen_operation(name):
    source = SOURCE.read_text()
    start = source.index("\n  (CheckFPAdvSIMDEnabled64 ())", source.index(f"def {EXECUTE}{name}"))
    end = source.index("\n  (V_set", start)
    return source[start + 1:end]


def instructions(name):
    operation = frozen_operation(name)
    loop = operation.index(" ← (( do\n    let loop_e_lower")
    binder = operation.rfind("  let (", 0, loop)
    return operation[:binder], operation[loop + len(" ← "):]


def make_format(mode, name):
    prefix, frozen_loop = instructions(name)
    negative = mode == "zero"
    int_order = mode == "ordered"
    root = f"{mode}Shape"
    opts = {
        "zero": ("(comparison : CompareOp)", "comparison", "()", "testZero comparison x"),
        "ordered": ("(cmp_eq is_unsigned : Bool)", "cmp_eq is_unsigned",
                    "extendedLane is_unsigned (element operand2 i l.bits)",
                    "if cmp_eq then x ≥b y else x >b y"),
        "bitwise": ("(and_test : Bool)", "and_test", "element operand2 i l.bits",
                    "if and_test then !(IsZero (x &&& y)) else x == y"),
    }
    params, args, y, test = opts[mode]
    if negative:
        alt_prefix, alt_loop = instructions("unary_cmp_int_lessthan_sisd")
        assert frozen_loop == alt_loop
        for offset, parameter in enumerate(("seedSite", "elementSite", "passedSite")):
            prefix = prefix.replace(str(4032 + offset), parameter)
        assert alt_prefix.replace("4051", "seedSite").replace("4052", "elementSite").replace(
            "4053", "passedSite") == prefix
        accumulator_type = "Int × BitVec datasize × Bool"
        acc_values, projected = "element, result, test_passed", "2.1"
        initial = "seed, resultSeed, mark"
        proof_vars = f"(seed : Int) (resultSeed : BitVec w) (mark : Bool)"
        y_definition = ""
        x = "(element operand i l.bits).toInt"
        init_call = "element result test_passed"
        operand_params = f"(operand : BitVec w)"
        target_params = "(operand : BitVec datasize)"
        operand_names = "operand"
        ports = "(d n : Fin 32)"
        call_ports = "d n"
        inputs = f"readV n w r"
        reads_more = ""
        first_read = "read"
        next_read = ""
        phase_extra = """  let seedSite := if negativeFamily then 4051 else 4032
  let elementSite := if negativeFamily then 4052 else 4033
  let passedSite := if negativeFamily then 4053 else 4034
"""
        sites = "zeroSites negativeFamily"
        runtime_mode = "(negativeFamily : Bool) "
        runtime_arg = "negativeFamily "
        target_model = f"""  if negativeFamily then
    {EXECUTE}unary_cmp_int_lessthan_sisd comparison d.val w l.lanes l.bits n.val
  else
    {EXECUTE}{name} comparison d.val w l.lanes l.bits n.val"""
        exact_phases = "by cases negativeFamily <;> rfl"
        case_ok = "cases negativeFamily <;>"
        write_fold = "resultSeed"
    else:
        input_type = "Int" if int_order else "BitVec esize"
        accum_value = "Int" if int_order else "BitVec l.bits"
        accumulator_type = f"({input_type}) × ({input_type}) × BitVec datasize × Bool"
        acc_values, projected = "element1, element2, result, test_passed", "2.2.1"
        initial = "left, right, resultSeed, mark"
        proof_vars = f"(left right : {accum_value}) (resultSeed : BitVec w) (mark : Bool)"
        y_definition = f"  let y := {y}\n"
        x = "extendedLane is_unsigned (element operand1 i l.bits)" if int_order else "element operand1 i l.bits"
        init_call = "element1 element2 result test_passed"
        operand_params = "(operand1 operand2 : BitVec w)"
        target_params = "(operand1 operand2 : BitVec datasize)"
        operand_names = "operand1 operand2"
        ports = "(d n m : Fin 32)"
        call_ports = "d n m"
        inputs = "(readV n w r) (readV m w r)"
        reads_more = "  have hm := agree_Z h m (VectorResult.reads_z m)\n"
        first_read, next_read = "readFirst", ", readSecond"
        phase_extra = "  let m := m.val\n"
        sites = "[4047, 4048, 4049, 4050]" if int_order else "[4043, 4044, 4045, 4046]"
        runtime_mode = ""
        runtime_arg = ""
        operation = "cmp_eq" if int_order else "and_test"
        extra = " is_unsigned" if int_order else ""
        target_model = f"  {EXECUTE}{name} {operation} d.val w l.lanes l.bits m.val n.val{extra}"
        exact_phases = "rfl"
        case_ok = ""
        write_fold = "resultSeed"
    label = mode.capitalize()
    records = "x, result, passes" if negative else "x, y, result, passes"
    overwrite = initial.replace("resultSeed", "seed")
    case_proof = r"""      simp only [""" + label + r"""Phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind,
        checked, Functor.map, EStateM.map, readV_run n w l.legal,
        occLabel_run, PreSail.undefined_bitvector_at, PreSail.undefined_int_at, PreSail.undefined_bool_at,
        PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
        Sail.BitVec.castWidth_eq, """ + label + "Write_run, " + root + "Value, zeroSites, BtiStep.bumpsState,\n"
    if not negative:
        case_proof = case_proof.replace("occLabel_run,", "readV_run m w l.legal, occLabel_run,")
    src = SOURCE.read_text()
    start = src.index("        loop_vars ← do\n", src.index("def " + EXECUTE + name))
    stop = src.index("\n      (pure loop_vars)", start)
    step_source = src[start + len("        loop_vars ← do\n"):stop]
    raw_step = "\n".join("    " + line for line in dedent(step_source).splitlines())
    progress_init = "seed resultSeed mark" if negative else "left right resultSeed mark"
    read_proofs = (
        "  have read := element_run operand i l.bits inside s\n" if negative else
        "  have readFirst := element_run operand1 i l.bits inside s\n"
        "  have readSecond := element_run operand2 i l.bits inside s\n"
    )
    arm_param = "_esize" if mode in ("zero", "ordered") else "esize"
    program = f"""
private abbrev {label}Acc ({arm_param} datasize : Nat) := {accumulator_type}

private def {label}Test {{w : Nat}} (l : Shape w) {params}
    {operand_params} (i : Nat) : Bool :=
  let x := {x}
{y_definition}  {test}

private def {label}Lane {{w : Nat}} (l : Shape w) {params}
    {operand_params} (i : Nat) : BitVec l.bits :=
  if {label}Test l {args} {operand_names} i then Ones (n := l.bits) else Zeros (n := l.bits)

private noncomputable def {label}Body {{esize datasize : Nat}} {params} {target_params}
    (e : Int) (acc : {label}Acc esize datasize) : SailM (ForInStep ({label}Acc esize datasize)) := do
  let ({acc_values}) := acc
  let next ← do
{raw_step}
  pure (.yield next)

private def {label}Step {{w : Nat}} (l : Shape w) {params}
    {operand_params} (i : Nat) (state : {label}Acc l.bits w) :
    {label}Acc l.bits w :=
  let x := {x}
{y_definition}  let passes := {label}Test l {args} {operand_names} i
  let result := insert state.{projected} i l.bits ({label}Lane l {args} {operand_names} i)
  ({records})

private theorem {label}Body_run {{w : Nat}} (l : Shape w) {params}
    {operand_params} (i : Nat) (hi : i < l.lanes)
    (state : {label}Acc l.bits w) (s : State) :
    {label}Body {args} {operand_names} i state s =
      .ok (.yield ({label}Step l {args} {operand_names} i state)) s := by
  have inside := l.inBounds i hi
{read_proofs}  have write (x : BitVec l.bits) := insert_run state.{projected} i l.bits x inside s
  simp only [{label}Body, {label}Step, {label}Lane, {label}Test, testZero, bind, EStateM.bind,
    Functor.map, EStateM.map, {first_read}{next_read}, extendedLane_run l.positive,
    Sail.BitVec.castWidth_eq, pure, EStateM.pure, write] <;> rfl

private noncomputable def {label}Loop {{esize datasize : Nat}} (elements : Int) {params}
    {target_params} (initial : {label}Acc esize datasize) : SailM ({label}Acc esize datasize) :=
  let ({acc_values}) := initial
{chr(10).join("  " + line for line in dedent(frozen_loop).splitlines())}

private noncomputable def {label}Write {{w : Nat}} (l : Shape w) {params}
    (d : Fin 32) {operand_params} (initial : {label}Acc l.bits w) : SailM Unit := do
  let final ← {label}Loop (esize := l.bits) l.lanes {args} {operand_names} initial
  V_set d.val w (Sail.BitVec.castWidth final.{projected})

private theorem {label}Write_run {{w : Nat}} (l : Shape w) {params} (d : Fin 32)
    {operand_params} {proof_vars} (s : State) :
    {label}Write l {args} d {operand_names} ({initial}) s =
      V_set d.val w (l.packed ({label}Lane l {args} {operand_names})) s := by
  have loop : {label}Loop (esize := l.bits) l.lanes {args} {operand_names} ({initial}) =
      EStateM.bind (forIn (m := SailM) (RangeFold.bounds l.lanes) ({initial})
        ({label}Body (esize := l.bits) {args} {operand_names})) (fun v => pure v) := rfl
  have run := RangeFold.run l.lanes ({label}Body (esize := l.bits) {args} {operand_names})
    ({label}Step l {args} {operand_names}) ({label}Body_run l {args} {operand_names}) ({initial}) s
  unfold {label}Write
  simp only [loop, bind, EStateM.bind, run, pure, EStateM.pure, Sail.BitVec.castWidth_eq]
  have proj := fold_project (List.range' 0 l.lanes) (fun (a : {label}Acc l.bits _) => a.{projected})
    (fun a i => {label}Step l {args} {operand_names} i a)
    (fun r i => insert r i l.bits ({label}Lane l {args} {operand_names} i))
    (by intros; rfl) ({initial})
  rw [proj, Shape.pack_overwrites]

def {root}Value {{w : Nat}} (l : Shape w) {params} {ports.replace('d ', '')} (r : Regs) :
    BitVec w :=
  l.packed ({label}Lane l {args} {f"({inputs})" if negative else inputs})

theorem {root}Value_reads {{w : Nat}} (l : Shape w) {params} {ports.replace('d ', '')} :
    ReadsRegs VectorResult.reads ({root}Value l {args} {call_ports.replace('d ', '')}) := by
  intro a b h
  have hn := agree_Z h n (VectorResult.reads_z n)
{reads_more}  simp [{root}Value, readV, hn{", hm" if not negative else ""}]

noncomputable def {root}Model {{w : Nat}} (l : Shape w) {runtime_mode}{params} {ports} : SailM Unit :=
{target_model}

private noncomputable def {label}Phases {{w : Nat}} (l : Shape w) {runtime_mode}{params} {ports} : SailM Unit := do
  let datasize := w
  let esize := l.bits
  let n := n.val
{phase_extra}{prefix}  {label}Write l {args} d {operand_names} ({init_call.replace(' ', ', ')})

theorem {root}Model_run {{w : Nat}} (l : Shape w) {runtime_mode}{params} {ports} :
    VectorResult.ResultEquation ({root}Model l {runtime_arg}{args} {call_ports})
      ({sites}) d ({root}Value l {args} {call_ports.replace('d ', '')}) := by
  intro s
  have phases : {root}Model l {runtime_arg}{args} {call_ports} =
      {label}Phases l {runtime_arg}{args} {call_ports} := {exact_phases}
  rw [phases]
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [{label}Phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    {case_ok}
{case_proof}        List.foldl_cons, List.foldl_nil, Bool.false_eq_true, ↓reduceIte] <;> rfl

#print axioms {root}Model_run
"""
    value_ports = ports.replace("d ", "")
    value_args = call_ports.replace("d ", "")
    program += f"""
def {mode}Value {{wide : Bool}} (l : Layout wide) {params} {value_ports} (r : Regs) : BitVec (dataSize wide) :=
  {root}Value (.vector l) {args} {value_args} r

theorem {mode}Value_reads {{wide : Bool}} (l : Layout wide) {params} {value_ports} :
    ReadsRegs VectorResult.reads ({mode}Value l {args} {value_args}) :=
  {root}Value_reads (.vector l) {args} {value_args}

noncomputable def {mode}Model {{wide : Bool}} (l : Layout wide) {runtime_mode}{params} {ports} : SailM Unit :=
  {root}Model (.vector l) {runtime_arg}{args} {call_ports}

theorem {mode}Model_run {{wide : Bool}} (l : Layout wide) {runtime_mode}{params} {ports} :
    VectorResult.ResultEquation ({mode}Model l {runtime_arg}{args} {call_ports})
      ({sites}) d ({mode}Value l {args} {value_args}) :=
  {root}Model_run (.vector l) {runtime_arg}{args} {call_ports}
"""
    return program


def generate():
    return HEADER + r"""
import IsaWitness.Std.Forms.VectorArithmetic.LongReduce
import IsaWitness.Std.Forms.VectorArithmetic.Geometry

/-! Exact SIMD zero, bitwise and ordered integer comparisons. Generated by tools/gen_vector_compare_program.py. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.VectorLogical IsaWitness.Std.Forms.VectorPermute
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.Std.Forms.VectorArithmetic

def zeroSites (negativeFamily : Bool) : List Nat :=
  if negativeFamily then [4051, 4052, 4053] else [4032, 4033, 4034]

private def testZero (comparison : CompareOp) (element : Int) : Bool :=
  match comparison with
  | .CompareOp_GT => element >b 0
  | .CompareOp_GE => element ≥b 0
  | .CompareOp_EQ => element == 0
  | .CompareOp_LE => element ≤b 0
  | .CompareOp_LT => element <b 0
""" + "\n".join(make_format(*item) for item in VARIANTS) + """
end IsaWitness.Std.Forms.VectorArithmetic
"""


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    path = STD / "Forms/VectorArithmetic/CompareProgram.lean"
    source = generate()
    source = lean_module_source(source)
    if args.check:
        assert path.read_text() == source
    else:
        path.write_text(source)


if __name__ == "__main__":
    main()
