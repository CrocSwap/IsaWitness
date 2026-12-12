#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
"""Generate vector and scalar saturating arithmetic with exact FPSR.QC effects."""

import argparse
import re
from dataclasses import dataclass
from textwrap import dedent, indent

from gen_reg_data import Field, HEADER, MODEL, STD, encoding, inventory
from gen_vector_compare_forms import new_effects
from simd_route_binding import adapter

from module_header import module_renderer

lean_module_source = module_renderer(
    "arithmetic", "dst", "encode_inj", "encode_mask", "encode_onto", "exec", "gatedExec",
    "gatedModel", "geometry", "input", "lane", "model", "rhs", "shiftValue", "src",
)

DIRECTORY = STD / "Forms/VectorArithmetic"


@dataclass(frozen=True)
class Operation:
    namespace: str
    suffix: str
    source: str
    carry: tuple[str, ...]
    math: str
    mnemonics: tuple[str, ...]
    inputs: tuple[tuple[str, str], ...]

    @property
    def model(self):
        family = "shift_left_sat" if self.immediate_shift else "arithmetic_" + self.suffix
        return "execute_aarch64_instrs_vector_" + family + "_sisd"

    @property
    def immediate_shift(self):
        return self.namespace == "SatImmediateLeft"

    @property
    def variable_shift(self):
        return self.namespace == "VariableShift"

    @property
    def mul_high(self):
        return self.namespace in ("MulHigh", "MulHighAcc")

    @property
    def with_destination(self):
        return any(r == "d" for _, r in self.inputs)

    @property
    def option(self):
        if self.immediate_shift:
            return "shift src_unsigned dst_unsigned"
        if self.namespace == "MulHighAcc":
            return "rounding sub_op"
        if self.namespace == "MulHigh":
            return "rounding"
        if self.variable_shift:
            return "rounding saturating is_unsigned"
        return "neg" if self.namespace == "SatNegAbs" else "is_unsigned"

    @property
    def signed_only(self):
        return self.namespace == "SatNegAbs" or self.mul_high

    @property
    def binary(self):
        return any(r == "m" for _, r in self.inputs)

    def frozen(self):
        raw = MODEL.with_name(self.source).read_text().split(f"def {self.model} ", 1)[1]
        raw = raw.split(" := do\n", 1)[1].split("\n\n\n", 1)[0]
        names = ", ".join(self.carry)
        pre, tail = raw.split(f"  let ({names}) ← ", 1)
        loop, end = tail.split("\n  (V_set", 1)
        lane = loop.split("loop_vars ← do\n", 1)[1].rsplit("\n      (pure loop_vars)", 1)[0]
        def model_calls(text):
            text = text.replace("readReg FPSR", "readReg Register.FPSR").replace(
                "writeReg FPSR", "writeReg Register.FPSR")
            if not self.variable_shift:
                return text
            pattern = r"let element ← \(\( do\n\s+if \(\(shift ≥b 0\) : Bool\).*?: SailM Int \)"
            text, rewrites = re.subn(pattern, "let element ← shiftAction rounding element shift",
                                     text, count=1, flags=re.S)
            assert rewrites == 1
            return text

        return pre, model_calls(loop), model_calls(dedent(lane)), "  (V_set" + end, re.findall(r"occLabel (\d+)", pre)


OPERATIONS = (
    Operation("SatNegAbs", "unary_diff_neg_sat", "M0969.lean", ("element", "result", "sat"),
              "if neg then -x else x.natAbs", ("Sqabs", "Sqneg"), (("operand", "n"),)),
    Operation("SatAdd", "binary_uniform_add_saturating", "M0969.lean",
              ("element1", "element2", "result", "sat", "sum"), "x + y",
              ("Sqadd", "Uqadd"), (("operand1", "n"), ("operand2", "m"))),
    Operation("SatSub", "binary_uniform_sub_saturating", "M0970.lean",
              ("diff", "element1", "element2", "result", "sat"), "x - y",
              ("Sqsub", "Uqsub"), (("operand1", "n"), ("operand2", "m"))),
    Operation("SatMixedAdd", "unary_add_saturating", "M0971.lean",
              ("op1", "op2", "result", "sat"), "x + y",
              ("Suqadd", "Usqadd"), (("operand", "n"), ("operand2", "d"))),
    Operation("VariableShift", "binary_uniform_shift", "M0970.lean", ("result", "sat"),
              "shiftValue rounding x y",
              ("Sqrshl", "Sqshl", "Srshl", "Sshl", "Uqrshl", "Uqshl", "Urshl", "Ushl"),
              (("operand1", "n"), ("operand2", "m"))),
    Operation("MulHigh", "binary_uniform_mul_int_doubling", "M0969.lean",
              ("element1", "element2", "product", "result", "sat"),
              "roundRight ((2 * x) * y) esize rounding",
              ("Sqdmulh", "Sqrdmulh"),
              (("operand1", "n"), ("operand2", "m"))),
    Operation("MulHighAcc", "binary_uniform_mul_int_doubling_accum", "M0969.lean",
              ("accum", "element1", "element2", "element3", "result", "sat"),
              "let accum := Int.shiftl z esize\n"
              "  roundRight (if sub_op then accum - 2 * (x * y) else accum + 2 * (x * y)) esize rounding",
              ("Sqrdmlah", "Sqrdmlsh"),
              (("operand1", "n"), ("operand2", "m"), ("operand3", "d"))),
    Operation("SatImmediateLeft", "shift_left_sat", "M0970.lean", ("element", "result", "sat"),
              "_shl_int_general x shift", (), (("operand", "n"),)),
)

MODEL_HEADER = """
import IsaWitness.Std.Forms.VectorArithmetic.SaturatingResult

/-! Exact saturating arithmetic lanes. Generated by tools/gen_vector_saturating.py. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.Std.Forms.VectorArithmetic
open SaturatingResult
"""

FORM_HEADER = """
import IsaWitness.Std.Decode.SimdSegments
import IsaWitness.Std.Forms.VectorArithmetic.SaturatingArithmetic
import IsaWitness.Std.UserView.SimdEffectsAuto

/-! Exact saturating arithmetic forms. Generated by tools/gen_vector_saturating.py. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.SimdSegments
open IsaWitness.Std.Forms.VectorLogical IsaWitness.Std.Forms.VectorPermute
open IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.Std.Forms.VectorArithmetic
open SaturatingResult (LaneShape)
"""


SHIFT_DEFS = """
private def shiftValue (rounding : Bool) (x amount : Int) : Int :=
  if amount ≥ 0 then Int.shiftl x (Sail.Int.toNatChecked amount)
  else
    let right := -amount
    let adjusted := if rounding then x + Int.shiftl 1 (Sail.Int.toNatChecked (right - 1)) else x
    Int.shiftr adjusted (Sail.Int.toNatChecked right)

private noncomputable def shiftAction (rounding : Bool) (x amount : Int) : SailM Int :=
  if amount ≥b 0 then pure (_shl_int_general x amount) else RShr x (-amount) rounding

private theorem shiftAction_run (rounding : Bool) (x amount : Int) (s : State) :
    shiftAction rounding x amount s = .ok (shiftValue rounding x amount) s := by
  by_cases h : 0 ≤ amount
  · simp [shiftAction, shiftValue, _shl_int_general, GE.ge, h, pure, EStateM.pure]
  · have negative : amount < 0 := by omega
    cases rounding <;>
      simp [shiftAction, shiftValue, negative, RShr, ArmFull.assert, PreSail.assert, bind, EStateM.bind,
        pure, EStateM.pure, GE.ge, h]
"""


def projection(index, length):
    return ".2" * index + (".1" if index < length - 1 else "")


def emit_model(op):
    pre, loop, lane, end, sites = op.frozen()
    names = ", ".join(op.carry)
    fields = {n: "BitVec w" if n == "result" else "Bool" if n == "sat" else "Int" for n in op.carry}
    types = " × ".join(fields.values())
    typed = " ".join(f"({n} : {t})" for n, t in fields.items())
    proj = projection(op.carry.index("result"), len(op.carry))
    destruct = ", ".join(n if n == "result" or op.variable_shift else "_" for n in op.carry)
    initial = " ".join(op.carry)
    option = op.option
    option_decl = f"({option} : Bool)"
    if op.immediate_shift:
        option_decl = "(shift : Int) (src_unsigned dst_unsigned : Bool)"
    unsigned = "false" if op.signed_only else "dst_unsigned" if op.immediate_shift else "is_unsigned"
    sites_lane = "bareSites false" if op.signed_only else "satSites is_unsigned"
    if op.variable_shift:
        sites_lane = "if saturating then satSites is_unsigned else []"
    saturate = "signedSat_run" if op.signed_only else "sat_run g.positive"
    if op.immediate_shift:
        sites_lane = "satSites dst_unsigned"
    clipped = f"clip g.bits {unsigned}"
    if op.variable_shift:
        clipped = "(fun x => if saturating then clip g.bits is_unsigned x else (lowBits g.bits x, false))"
    shift_simp = ", shiftAction_run, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, mark, lowBits" if op.variable_shift else ""
    split = "  cases saturating <;>\n" if op.variable_shift else ""
    finish = """      repeat' (first | rfl | split <;> rename_i h <;> simp only [mark, h, ↓reduceIte])"""
    if op.variable_shift:
        finish = """      try rfl
  generalize (clip g.bits is_unsigned
    (shiftValue rounding (extendedLane is_unsigned (element operand1 i g.bits))
      (Sail.BitVec.extractLsb (element operand2 i g.bits) 7 0).toInt)).2 = didSaturate
  cases didSaturate <;> rfl"""

    shift_defs = SHIFT_DEFS if op.variable_shift else ""
    width_param = " (esize : Nat)" if op.mul_high else ""
    width_arg = " g.bits" if op.mul_high else ""
    if op.mul_high:
        shift_simp = ", roundRight_run g.positive"

    reads = " ".join(n for n, _ in op.inputs)
    reg_names = " ".join(dict.fromkeys([r for _, r in op.inputs]))
    reg_args = " ".join(r for r in ("n", "m") if r in reg_names)
    model_regs = "m.val n.val" if op.binary else "n.val"
    model_args = f"w g.lanes g.bits {model_regs} {option}"
    if op.immediate_shift:
        model_args = "w dst_unsigned g.lanes g.bits n.val shift src_unsigned"
    pure_reads = " ".join(f"(readV {r} w rgs)" for _, r in op.inputs)
    body_reads = ", ".join(f"element_run {n} i g.bits fit" for n, _ in op.inputs)
    second = ("(fun v => (Sail.BitVec.extractLsb v 7 0).toInt)" if op.variable_shift else
              f"extendedLane {unsigned}")
    operand_calcs = [f"  let {key} := {expr} (element {n} i g.bits)" for (n, _), key, expr in zip(
        op.inputs, ("x", "y", "z"), (("BitVec.toInt",) * len(op.inputs) if op.signed_only else
                                (f"extendedLane (!{option})" if op.namespace == "SatMixedAdd" else
                                 f"extendedLane {'src_unsigned' if op.immediate_shift else unsigned}", second)))]
    x_y = "\n".join(operand_calcs)
    input_decls = "\n".join(f"  let {r} := {x}.val" for x, r in (
        [("dst", "d"), ("src", "n")] + ([("rhs", "m")] if op.binary else [])))
    agrees = "\n".join(f"  have h{r} := agree_Z same {r} (VectorResult.reads_z {r})"
                       for r in reg_names.split())
    eqs = ", ".join("h" + r for r in reg_names.split())
    calc = " ".join(n for n in ("x", "y", "z")[:len(op.inputs)])
    regdefs = "d " + reg_args
    spec_regdefs = " ".join(dict.fromkeys((["d"] if "d" in reg_names else []) + reg_args.split()))
    extra_phase = " rhs" if op.binary else ""
    values = {"element1": "x", "element2": "y", "element3": "z", "op1": "x", "op2": "y",
              "result": f"insert acc{proj} i g.bits clipped.1", "sat": "clipped.2"}
    if op.variable_shift:
        values["sat"] = "if saturating then clipped.2 else acc.2"
    result = ", ".join(values.get(n, "raw") for n in op.carry)
    width_proof = ""
    width_simp = ""
    if op.immediate_shift:
        width_proof = """  have legalWidth : ((((((w == 8) || (w == 16)) || (w == 32)) ||
        (w == 64)) || (w == 128))) = true := by
    rcases g.legal with h | h | h | h | h <;> subst w <;> decide
"""
        width_simp = ", legalWidth, ArmFull.assert, PreSail.assert, ↓reduceIte"
    return f"""
namespace {op.namespace}
{shift_defs}
private abbrev Carry (w : Nat) := {types}

private def arithmetic {option_decl}{width_param} ({calc} : Int) : Int :=
  {op.math}

private def input {{w : Nat}} (g : LaneShape w) {option_decl} ({reads} : BitVec w) (i : Nat) : Int :=
{x_y}
  arithmetic {option}{width_arg} {calc}

private def lane {{w : Nat}} (g : LaneShape w) {option_decl} ({reads} : BitVec w) (i : Nat) :
    BitVec g.bits × Bool := {clipped} (input g {option} {reads} i)

private def step {{w : Nat}} (g : LaneShape w) {option_decl}
    ({reads} : BitVec w) (acc : Carry w) (i : Nat) : Carry w :=
{x_y}
  let raw := arithmetic {option}{width_arg} {calc}
  let clipped := {clipped} raw
  ({result})

private noncomputable def body {{datasize : Nat}} (esize : Nat) {option_decl}
    ({reads} : BitVec datasize) (e : Int) (acc : Carry datasize) :
    SailM (ForInStep (Carry datasize)) := do
  let ({destruct}) := acc
  let next ← do
{indent(lane, "    ")}
  pure (.yield next)

private theorem body_run {{w : Nat}} (g : LaneShape w) {option_decl}
    ({reads} : BitVec w) (i : Nat) (hi : i < g.lanes) (acc : Carry w) (s : State) :
    body g.bits {option} {reads} i acc s =
      .ok (.yield (step g {option} {reads} acc i))
        (mark (lane g {option} {reads} i).2 (BtiStep.bumpsState ({sites_lane}) s)) := by
  have fit := g.inBounds i hi
{split}  simp only [body, step, lane, input, arithmetic, bind, EStateM.bind, Functor.map, EStateM.map,
    {body_reads}, extendedLane_run g.positive,
    Sail.BitVec.castWidth_eq, {saturate}, insert_run acc{proj} i g.bits _ fit,
    pure, EStateM.pure{shift_simp}] <;>
{finish}

private noncomputable def loop {{w : Nat}} (esize : Nat) (elements : Int) {option_decl}
    ({reads} : BitVec w) {typed} : SailM (Carry w) :=
  let datasize := w
  {loop}

private theorem loop_run {{w : Nat}} (g : LaneShape w) {option_decl}
    ({reads} : BitVec w) (acc : Carry w) (s : State) :
    (let ({names}) := acc; loop g.bits g.lanes {option} {reads} {initial}) s =
      .ok ((List.range' 0 g.lanes).foldl (step g {option} {reads}) acc)
        (mark (pack g (lane g {option} {reads})).2
          (BtiStep.bumpsState (List.replicate g.lanes ({sites_lane})).flatten s)) := by
  rcases acc with ⟨{names}⟩
  change EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds g.lanes) ({names})
      (body g.bits {option} {reads})) (fun v => pure v) s = _
  simp only [EStateM.bind, forIn_run _ _ _ _ _ (body_run g {option} {reads}), pure, EStateM.pure, pack]

private theorem project {{w : Nat}} (g : LaneShape w) {option_decl}
    ({reads} : BitVec w) (acc : Carry w) :
    ((List.range' 0 g.lanes).foldl (step g {option} {reads}) acc){proj} =
      (pack g (lane g {option} {reads})).1 :=
  pack_project g (·{proj}) (step g {option} {reads}) (lane g {option} {reads})
    (fun _ _ => rfl) acc

def sites {{w : Nat}} (g : LaneShape w) {option_decl} : List Nat :=
  [{", ".join(sites)}] ++ (List.replicate g.lanes ({sites_lane})).flatten

def value {{w : Nat}} (g : LaneShape w) {option_decl} ({spec_regdefs} : Fin 32) (rgs : Regs) :
    BitVec w × Bool := pack g (lane g {option} {pure_reads})

theorem value_reads {{w : Nat}} (g : LaneShape w) {option_decl} ({spec_regdefs} : Fin 32) :
    ReadsRegs VectorResult.reads (value g {option} {spec_regdefs}) := by
  intro a b same
{agrees}
  simp [value, readV, {eqs}]

noncomputable def model {{w : Nat}} (g : LaneShape w) {option_decl} ({regdefs} : Fin 32) : SailM Unit :=
  {op.model} d.val {model_args}

private noncomputable def phases {{w : Nat}} (g : LaneShape w) {option_decl}
    (dst src{extra_phase} : Fin 32) : SailM Unit := do
  let datasize := w
  let esize := g.bits
{input_decls}
{pre.rstrip()}
  let ({names}) ← loop esize g.lanes {option} {reads} {initial}
{end.rstrip()}

theorem model_run {{w : Nat}} (g : LaneShape w) {option_decl} ({regdefs} : Fin 32) :
    ResultEquation (model g {option} {regdefs}) (sites g {option}) d (value g {option} {spec_regdefs}) := by
  intro s
  have exactModel : model g {option} {regdefs} = phases g {option} {regdefs} := rfl
  rw [exactModel]
{width_proof}  have read (i : Fin 32) (t : State) := readV_run i w g.legal t
  have runs ({reads} : BitVec w) {typed} (t : State) := loop_run g {option} {reads} ({names}) t
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked, Functor.map, EStateM.map,
      read, occLabel_run, PreSail.undefined_bitvector_at, PreSail.undefined_int_at,
      PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure, Sail.BitVec.castWidth_eq, runs, project, value, sites, bumps_append,
      BtiStep.bumpsState_regs{width_simp}]
    rfl

#print axioms model_run
end {op.namespace}
"""


def emit_form(op, name, scalar):
    suffix = "sisd" if scalar else "simd"
    label = name + ("Scalar" if scalar else "Vector")
    register = "_reg" if op.variable_shift and name in ("Sqshl", "Uqshl") else ""
    if op.mul_high:
        register = "_vec"
    form = f"{name.lower()}_advsimd{register}_aarch64_instrs_vector_arithmetic_{op.suffix}_{suffix}"
    mask, value, see = inventory(form)
    fields = [Field("rd", 0, 5), Field("rn", 5, 5)]
    if op.binary:
        fields.append(Field("rm", 16, 5))
    fields.append(Field("size", 22, 2))
    args = [(f.low, f.width, f.name) for f in fields] + [(29, 1, None)]
    if op.variable_shift:
        args[2:2] = [(11, 1, None), (12, 1, None)]
    if not scalar:
        fields.append(Field("q", 30, 1))
        args.append((30, 1, "q"))
    if op.namespace == "MulHighAcc":
        args = [entry for entry in args if entry[0] != 29]
        args.insert(2, (11, 1, None))
    flag = int(bool((value >> 29) & 1))
    opt = str(bool(flag)).lower()
    if op.variable_shift:
        sat = bool((value >> 11) & 1)
        rounding = bool((value >> 12) & 1)
        opt = f"{str(rounding).lower()} {str(sat).lower()} {opt}"
    if op.namespace == "MulHighAcc":
        opt = f"true {str(bool((value >> 11) & 1)).lower()}"
    rm_def = "private def rhs (x : Fields) : Fin 32 := ⟨x.rm.toNat, x.rm.isLt⟩" if op.binary else ""
    m = " (rhs x)" if op.binary else ""
    d = " (dst x)" if op.with_destination else ""
    result_width = "8 <<< x.size.toNat" if scalar else "dataSize (x.q == 1#1)"
    geom = ("some (LaneShape.scalar x.size)" if scalar else
            "(Layout.fromEncoding x.size (x.q == 1#1)).map LaneShape.vector")
    if op.variable_shift and scalar and not sat:
        geom = "if x.size == 3#2 then some (LaneShape.scalar x.size) else none"
    if op.mul_high:
        geom = f"if x.size == 0#2 || x.size == 3#2 then none else {geom}"
    decoded = " ".join(f"{(value >> low) & 1}#1" if name is None else f"x.{name}"
                       for low, _, name in args)
    fields_vars = ", ".join(f.name for f in sorted(fields, key=lambda f: -f.low))
    split_q = "  all_goals rcases Regime.bit1_cases q with rfl | rfl\n" if not scalar else ""
    generated = f"""
namespace {label}

{encoding(form, mask, value, fields)}
{adapter(form, args, fields=fields)}
private def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
private def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩
{rm_def}

private def geometry (x : Fields) : Option (LaneShape ({result_width})) :=
  {geom}

private noncomputable def model (x : Fields) : SailM Unit :=
  match geometry x with
  | none => sailThrow (.Error_Undefined ())
  | some g => {op.namespace}.model g {opt} (dst x) (src x){m}

private def exec : BtiStep.ExecSpec Fields :=
  SaturatingResult.guardedExec geometry dst (fun _ g => {op.namespace}.sites g {opt})
    (fun x g => {op.namespace}.value g {opt}{d} (src x){m})
    (fun x g => {op.namespace}.value_reads g {opt}{d} (src x){m})

private theorem exec_eq : ReadyBtiStep.ExecEq model exec := by
  intro x s ready
  cases eq : geometry x with
  | none => simp only [model, exec, SaturatingResult.guardedExec, eq]; rfl
  | some g =>
    simp only [model, exec, SaturatingResult.guardedExec, eq]
    exact SaturatingResult.result_run g.legal ({op.namespace}.model_run g {opt} (dst x) (src x){m}) s ready

private theorem decodeFields (x : Fields) (s : State) :
    decode_{form} {decoded} s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases x with ⟨{fields_vars}⟩
  rcases Regime.bit2_cases size with rfl | rfl | rfl | rfl
{split_q}  all_goals
    simp (config := {{decide := true}}) only [decode_{form}, geometry, model, Layout.fromEncoding,
      LaneShape.scalar, LaneShape.vector, {op.namespace}.model, Layout.bits, Layout.lanes, Layout.pairs,
      dataSize, Option.map, dst, src{", rhs" if op.binary else ""}, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind] <;> rfl

theorem decode_eq : RangedBtiStep.DecodeEq encode model form [] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  exact decodeFields x {{ s with regs := Register.SEE.set {see} s.regs }}

noncomputable def spec : FormSpec form :=
  BtiStep.spec exec [] encode encode_mask encode_inj (fun w h _ => encode_onto w h) (by decide) rfl

theorem step : StepTheorem spec := ReadyBtiStep.spec_step decode_eq exec_eq

#isaw_lint spec
#print axioms step
{new_effects()}
end {label}
"""


    if op.namespace == "MulHighAcc":
        generated = generated.replace("(fun _ => model x) s := by",
            "(fun _ => if featureAt s.regs .FEAT_RDM then model x else sailThrow (.Error_Undefined ())) s := by")
        generated = generated.replace("  all_goals\n    simp (config",
            "  all_goals cases hf : featureAt s.regs .FEAT_RDM\n  all_goals\n    simp (config")
        generated = generated.replace(
            "Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind]",
            "Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind,\n      "
            "HaveQRDMLAHExt, feature_run, hf, Bool.not_true, Bool.not_false]")
        before = f"""theorem decode_eq : RangedBtiStep.DecodeEq encode model form [] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  exact decodeFields x {{ s with regs := Register.SEE.set {see} s.regs }}
"""
        after = f"""private noncomputable def gatedModel := FeatureProgram.body .FEAT_RDM model
private def gatedExec := FeatureProgram.wrap .FEAT_RDM exec

private theorem gatedExec_eq : ReadyBtiStep.ExecEq gatedModel gatedExec := by
  intro x s ready
  cases hf : featureAt s.regs .FEAT_RDM <;>
    simp only [gatedModel, gatedExec, FeatureProgram.body, FeatureGate.guard, FeatureProgram.wrap,
      Prog.run_test, hf, Bool.false_eq_true, ↓reduceIte, Prog.run_raise]
  · rfl
  · exact exec_eq x s ready

theorem decode_eq : RangedBtiStep.DecodeEq encode gatedModel form [] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  let t : State := {{s with regs := Register.SEE.set {see} s.regs}}
  change decode_{form} {decoded} t =
    EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => gatedModel x) t
  unfold gatedModel FeatureProgram.body
  rw [← FeatureGate.move_after_end .FEAT_RDM t _ _ ready.aarch64 ready.aa64el0]
  exact decodeFields x t
"""
        assert before in generated
        generated = generated.replace(before, after)
        generated = generated.replace("BtiStep.spec exec []", "BtiStep.spec gatedExec []")
        generated = generated.replace(
            "ReadyBtiStep.spec_step decode_eq exec_eq",
            "ReadyBtiStep.spec_step decode_eq gatedExec_eq")
    return generated


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    suffix = "\nend IsaWitness.Std.Forms.VectorArithmetic\n"
    model = HEADER + MODEL_HEADER + "".join(emit_model(op) for op in OPERATIONS) + suffix
    forms_dir = "SaturatingArithmeticForms"
    shards = {}
    for op in OPERATIONS:
        if not op.mnemonics:
            continue
        # Variable shifts account for nearly half the forms. Keep each mnemonic's
        # scalar and vector proofs together without putting the whole group in one module.
        groups = (
            [(op.namespace + mnemonic, (mnemonic,)) for mnemonic in op.mnemonics]
            if op.variable_shift else [(op.namespace, op.mnemonics)]
        )
        for name, mnemonics in groups:
            forms = "".join(
                emit_form(op, mnemonic, scalar)
                for mnemonic in mnemonics for scalar in (True, False)
                if not (mnemonic == "Ushl" and not scalar)
            )
            shards[name] = HEADER + FORM_HEADER + forms + suffix
    imports = "".join(
        f"import IsaWitness.Std.Forms.VectorArithmetic.{forms_dir}.{name}\n"
        for name in shards
    )
    facade = HEADER + imports + (
        "\n/-! Exact saturating arithmetic forms. Generated by tools/gen_vector_saturating.py. -/\n"
    )
    outputs = {"SaturatingArithmetic": model, forms_dir: facade}
    outputs.update({f"{forms_dir}/{name}": text for name, text in shards.items()})
    for file, text in outputs.items():
        path = DIRECTORY / f"{file}.lean"
        text = lean_module_source(text)
        if args.check:
            assert path.read_text() == text, path
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)


if __name__ == "__main__":
    main()
