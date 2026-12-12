#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
"""Generate the exact per-lane widen/shift and narrow loops without dropping their draw sites."""
from argparse import ArgumentParser
from pathlib import Path
from textwrap import dedent

from gen_reg_data import HEADER, MODEL, STD

from module_header import module_renderer

lean_module_source = module_renderer(
    "elementValue", "laneValue", "packedResult", "shiftValue",
)


def fragment(widen, right_shift=False):
    if right_shift:
        model_file, name, finish = "M0966", "vector_shift_right_narrow_logical", "\n  (Vpart_set"
    elif widen:
        model_file, name, finish = "M0970", "vector_shift_left_long", "\n  (V_set"
    else:
        model_file, name, finish = "M0971", "vector_arithmetic_unary_extract_nosat", "\n  (Vpart_set"
    source = MODEL.with_name(model_file + ".lean").read_text().split(
        "def execute_aarch64_instrs_" + name, 1)[1]
    loop = source.split("  let (element, result) ← ", 1)[1].split(finish, 1)[0]
    loop = dedent(loop)
    if right_shift:
        loop = loop.replace("RShr (BitVec.toNat w__0) shift round", "RShr (BitVec.toNat w__0) shift.val rounding")
    if widen:
        loop = loop.replace("(Sail.Int.toNatChecked ((2 *i esize)))", "(2 * esize)")
    body = dedent(loop.rsplit("(pure loop_vars)", 1)[0].split("loop_vars ← do\n", 1)[1]).rstrip()
    body = body.replace("Elem_read operand e", "Elem_read operand i").replace("Elem_set result e", "Elem_set result i")
    body = body.replace("(pure ((element, result)))", "pure (.yield (element, result))")
    return name, "\n".join("  " + line for line in loop.splitlines()), "\n".join(
        "  " + line for line in body.splitlines())


def generate_variant(widen, right_shift=False):
    name, loop, body = fragment(widen, right_shift)
    ns, seed_site, elem_site = ("WidenShift", 4982, 4983) if widen else ("Narrow", 5030, 5031)
    if right_shift:
        ns, seed_site, elem_site = "RightNarrow", 4740, 4741
    result_w, operand_w = (128, 64) if widen else (64, 128)
    dst_size, src_size = ("2 * l.bits", "l.bits") if widen else ("l.bits", "2 * l.bits")
    param = " (shift : Int) (is_unsigned : Bool)" if widen else ""
    args = " shift is_unsigned" if widen else ""
    etype = "Int" if widen else "BitVec (2 * esize)"
    etype_l = etype.replace("esize", "l.bits")
    result_expr = "lowBits (2 * l.bits) elt" if widen else (
        "Sail.BitVec.castWidth (Sail.BitVec.extractLsb elt (Sail.Int.toNatChecked ((l.bits : Int) - 1)) 0)")
    element = " _shl_int_general (extendedLane is_unsigned (element operand i l.bits)) shift" if widen else (
        " element operand i (2 * l.bits)")
    model_lane = (
        "integer_subrange (_shl_int_general (extendedLane is_unsigned (element operand i l.bits)) shift) "
        "(2 * (l.bits : Int) - 1) 0"
        if widen else
        "Sail.BitVec.extractLsb (element operand i (2 * l.bits)) "
        "(Sail.Int.toNatChecked ((l.bits : Int) - 1)) 0"
    )
    read_fit, write_fit = ("l.srcBound i hi", "doubleBound l i hi") if widen else (
        "doubleBound l i hi", "l.srcBound i hi")
    site_element = "undefined_int_at (← occLabel 4983) ()" if widen else (
        "Sail.BitVec.castWidth (m := 2 * l.bits) <$> undefined_bitvector_at\n    (← occLabel 5031) (Sail.Int.toNatChecked (2 * (l.bits : Int)))")
    read = "Parts.read high n r" if widen else "readV n 128 r"
    write = "packedResult l" if widen else "Parts.write high d (packedResult l"
    expr = f"({write}{args} ({read})" + (")" if widen else ") r)")
    prefix_read = ("Vpart_read n.val high.toNat 64" if widen else "V_read n.val 128")
    result_type = "128" if widen else "dataSize high"
    model_extra = " l.bits n.val high.toNat shift is_unsigned" if widen else " l.bits n.val high.toNat"
    result_effect = "V_set d.val 128" if widen else "Vpart_set d.val high.toNat 64"
    width_param = "(datasize esize : Nat)"
    state_read = ("Parts.read_run high n" if widen else "readV_run n 128 (dataSize_legal true)")
    state_write = "" if widen else ", Parts.write_run"
    width_projection = "2 * l.bits" if widen else "l.bits"
    seed_zero = f"BitVec {result_w}"
    phase_proof = f"cases l <;> unfold model phases finish execute_aarch64_instrs_{name} <;> rfl" if widen else "rfl"
    scale_proof = "" if widen else (
        "  have scale : Sail.Int.toNatChecked (2 * (l.bits : Int)) = 2 * l.bits := by cases l <;> rfl\n"
    )
    scale_simp = "" if widen else ", scale"
    read_bridge = "" if widen else """
  have rawRead :
      (((Sail.BitVec.castWidth (m := 2 * l.bits)) <$>
        Elem_read operand (i : Int) (Sail.Int.toNatChecked (2 * (l.bits : Int)))) : SailM _) s =
      .ok (element operand i (2 * l.bits)) s := by
    generalize h : Sail.Int.toNatChecked (2 * (l.bits : Int)) = size
    have eq : size = 2 * l.bits := h.symm.trans scale
    clear h
    subst size
    simp only [Functor.map, EStateM.map, read, Sail.BitVec.castWidth_eq]
"""
    read_simp = "Functor.map, EStateM.map, read" if widen else "rawRead"
    setup = ""
    value_name = "value"
    reads_name = "value_reads"
    model_name = "model"
    run_name = "model_run"
    legacy = ""
    shift_simp = ""
    lane_simp = ""
    model_packed = "packedResult l" + args + " operand" if widen else "Parts.write high d (packedResult l operand) s.regs"
    if right_shift:
        param = " (shift : Shift) (rounding : Bool)"
        args = " shift rounding"
        etype = etype_l = "Int"
        element = " shiftValue ((element operand i (2 * l.bits)).toNat : Int) shift rounding"
        result_expr = "lowBits l.bits elt"
        model_lane = "integer_subrange (elementValue l shift rounding operand i) ((l.bits : Int) - 1) 0"
        site_element = f"undefined_int_at (← occLabel {elem_site}) ()"
        model_extra = " l.bits n.val high.toNat rounding shift.val"
        expr = "(Parts.write high d (packedResult l shift rounding (readV n 128 r)) r)"
        model_packed = "Parts.write high d (packedResult l shift rounding operand) s.regs"
        shift_simp = ", shift_run"
        lane_simp = "  simp only [elementValue] at laneEq\n"
        value_name = "valueWithRounding"
        reads_name = "valueWithRounding_reads"
        model_name = "modelWithRounding"
        run_name = "modelWithRounding_run"
        legacy = """
/-- Preserve the unrounded SHRN entry points. -/
abbrev value (l : Layout false) (shift : Shift) := valueWithRounding l shift false

theorem value_reads (l : Layout false) (shift : Shift) (high : Bool) (d n : Fin 32) :
    ReadsRegs VectorResult.reads (value l shift high d n) :=
  valueWithRounding_reads l shift false high d n

noncomputable abbrev model (l : Layout false) (shift : Shift) := modelWithRounding l shift false

theorem model_run (l : Layout false) (shift : Shift) (high : Bool) (d n : Fin 32) :
    VectorResult.ResultEquation (model l shift high d n) [4740, 4741] d (value l shift high d n) :=
  modelWithRounding_run l shift false high d n

#print axioms model_run
"""
        setup = """
abbrev Shift := {amount : Int // 0 < amount}

private def shiftValue (value : Int) (shift : Shift) (rounding : Bool) : Int :=
  let biased := if rounding then value + Int.shiftl 1 (Sail.Int.toNatChecked (shift.val - 1)) else value
  Int.shiftr biased (Sail.Int.toNatChecked shift.val)

private theorem shift_run (value : Int) (shift : Shift) (rounding : Bool) (s : State) :
    RShr value shift.val rounding s = .ok (shiftValue value shift rounding) s := by
  have pos : (shift.val >b 0) = true := decide_eq_true shift.property
  cases rounding <;>
    simp only [shiftValue, RShr, pos, ArmFull.assert, PreSail.assert, Bool.false_eq_true,
      Bool.true_eq, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure] <;> rfl
"""
    return f"""
namespace {ns}
{setup}
private def elementValue (l : Layout false){param} (operand : BitVec {operand_w}) (i : Nat) :
    {etype_l} :={element}

private def laneValue (l : Layout false){param} (operand : BitVec {operand_w}) (i : Nat) :
    BitVec ({dst_size}) :=
  let elt := elementValue l{args} operand i
  {result_expr}

private noncomputable def body (esize : Nat){param} (operand : BitVec {operand_w})
    (i : Int) (acc : {etype} × BitVec {result_w}) :
    SailM (ForInStep ({etype} × BitVec {result_w})) := do
  let (_, result) := acc
{body.replace("BitVec (2 * datasize)", "BitVec 128").replace("BitVec datasize", "BitVec 64").replace("BitVec (datasize * 2)", "BitVec 128")}

private def step (l : Layout false){param} (operand : BitVec {operand_w}) (i : Nat)
    (acc : {etype_l} × {seed_zero}) : {etype_l} × {seed_zero} :=
  (elementValue l{args} operand i, insert acc.2 i ({dst_size}) (laneValue l{args} operand i))

private theorem body_run (l : Layout false){param} (operand : BitVec {operand_w}) (i : Nat)
    (hi : i < l.lanes) (acc : {etype_l} × {seed_zero}) (s : State) :
    body l.bits{args} operand i acc s = .ok (.yield (step l{args} operand i acc)) s := by
  have read := element_run operand i ({src_size}) ({read_fit}) s
  have write := insert_run acc.2 i ({dst_size}) (laneValue l{args} operand i) ({write_fit}) s
{scale_proof}{read_bridge}  rcases acc with ⟨prior, result⟩
  simp only [body, bind, EStateM.bind, {read_simp}, Sail.BitVec.castWidth_eq,
    extendedLane_run l.width_pos, pure, EStateM.pure{shift_simp}]
  have laneEq : (Sail.BitVec.castWidth ({model_lane}) : BitVec ({dst_size})) =
      laneValue l{args} operand i := by
    simp only [laneValue, elementValue, lowBits, Int.natCast_mul] <;> rfl
{lane_simp}  rw [laneEq, write]
  rfl

private noncomputable def loop {width_param} (elements : Int){param}
    (operand : BitVec {'datasize' if widen else '(2 * datasize)'})
    (element : {etype}) (result : BitVec {'(datasize * 2)' if widen else 'datasize'}) :
    SailM ({etype} × BitVec {'(datasize * 2)' if widen else 'datasize'}) :=
{loop}

private def packedResult (l : Layout false){param} (operand : BitVec {operand_w}) : {seed_zero} :=
  (List.range' 0 l.lanes).foldl
    (fun r i => insert r i ({dst_size}) (laneValue l{args} operand i)) 0

private theorem loop_run (l : Layout false){param} (operand : BitVec {operand_w})
    (initial : {etype_l}) (seed : {seed_zero}) (s : State) :
    (do let (_, v) ← loop 64 l.bits l.lanes{args} operand initial seed
        pure v : SailM ({seed_zero})) s = .ok (packedResult l{args} operand) s := by
  change EStateM.bind (EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds l.lanes) (initial, seed) (body l.bits{args} operand))
    (fun v => pure v)) (fun v => pure v.2) s = _
  simp only [EStateM.bind, RangeFold.run _ _ _ (body_run l{args} operand), pure, EStateM.pure]
  rw [fold_project _ Prod.snd _ (fun r i => insert r i ({dst_size}) (laneValue l{args} operand i))
    (by intros; rfl)]
  simp only [packedResult, insert_aligned _ _ _ (show 0 < {width_projection} from by
    have h := l.width_pos; omega)]
  exact congrArg (fun bits => EStateM.Result.ok bits s)
    (fold_seed (laneValue l{args} operand) (by have h := l.width_pos; omega)
      ({'doubleCovers l' if widen else 'l.covers'}) seed 0)

def {value_name} (l : Layout false){param} (high : Bool) (d n : Fin 32) (r : Regs) :
    BitVec ({result_type}) := {expr}

theorem {reads_name} (l : Layout false){param} (high : Bool) (d n : Fin 32) :
    ReadsRegs VectorResult.reads ({value_name} l{args} high d n) := by
  intro a b h
  have hn := agree_Z h n (VectorResult.reads_z n)
  have hd := agree_Z h d (VectorResult.reads_z d)
  cases high <;> simp [{value_name}, Parts.read, Parts.write, readV, hn, hd] <;> rfl

noncomputable def {model_name} (l : Layout false){param} (high : Bool) (d n : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_{name} d.val 64 l.lanes{model_extra}

private noncomputable def finish (l : Layout false){param} (high : Bool) (d : Fin 32)
    (operand : BitVec {operand_w}) (initial : {etype_l}) (seed : {seed_zero}) : SailM Unit := do
  let (_, result) ← loop 64 l.bits l.lanes{args} operand initial seed
  {result_effect} (Sail.BitVec.castWidth result)

private noncomputable def phases (l : Layout false){param} (high : Bool) (d n : Fin 32) :
    SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let input ← Sail.BitVec.castWidth (m := {operand_w}) <$> ({prefix_read})
  let seed ← Sail.BitVec.castWidth (m := {result_w}) <$>
    undefined_bitvector_at (← occLabel {seed_site}) {result_w}
  let initial ← {site_element}
  finish l{args} high d input initial seed

private theorem finish_run (l : Layout false){param} (high : Bool) (d : Fin 32)
    (operand : BitVec {operand_w}) (initial : {etype_l}) (seed : {seed_zero}) (s : State) :
    finish l{args} high d operand initial seed s =
      V_set d.val ({result_type}) ({model_packed}) s := by
  have ran := loop_run l{args} operand initial seed s
  simp only [bind, EStateM.bind, pure, EStateM.pure] at ran
  cases hx : loop 64 l.bits l.lanes{args} operand initial seed s with
  | error e t => simp [hx] at ran
  | ok v t =>
    rw [hx] at ran
    have hv := (EStateM.Result.ok.inj ran).1
    have same := (EStateM.Result.ok.inj ran).2
    subst t
    simp only [finish, bind, EStateM.bind, hx, Sail.BitVec.castWidth_eq, hv{state_write}]

private theorem phases_eq (l : Layout false){param} (high : Bool) (d n : Fin 32) :
    {model_name} l{args} high d n = phases l{args} high d n := by
  {phase_proof}

theorem {run_name} (l : Layout false){param} (high : Bool) (d n : Fin 32) :
    VectorResult.ResultEquation ({model_name} l{args} high d n) [{seed_site}, {elem_site}] d
      ({value_name} l{args} high d n) := by
  intro s
{scale_proof}  rw [phases_eq]
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked, Functor.map,
      EStateM.map, {state_read}, occLabel_run, PreSail.undefined_bitvector_at,
      PreSail.undefined_int_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
      EStateM.get, pure, EStateM.pure, Sail.BitVec.castWidth_eq{scale_simp},
      {value_name}, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]
    rw [finish_run] <;> rfl

#print axioms {run_name}
{legacy}end {ns}
"""


def generate(right_shift=False):
    header = HEADER + """
import IsaWitness.Std.Forms.VectorArithmetic.Parts
import IsaWitness.Std.Forms.VectorArithmetic.LongReduce

/-! Exact SIMD widening shift and narrowing extract. Generated by tools/gen_vector_resize_program.py. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.VectorLogical IsaWitness.Std.Forms.VectorPermute
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.Std.Forms.VectorArithmetic

private theorem doubleCovers (l : Layout false) : l.lanes * (2 * l.bits) = 128 := by
  have covers : l.lanes * l.bits = 64 := l.covers
  rw [Nat.mul_left_comm, covers]

private theorem doubleBound (l : Layout false) (i : Nat) (hi : i < l.lanes) :
    (i + 1) * (2 * l.bits) ≤ 128 := by
  rw [← doubleCovers l]
  exact Nat.mul_le_mul_right _ hi
"""
    if right_shift:
        header = header.replace("Exact SIMD widening shift and narrowing extract.",
                                "Exact SIMD narrowing logical right shift.")
        body = generate_variant(False, right_shift=True)
    else:
        body = generate_variant(True) + generate_variant(False)
    return header + body + "\nend IsaWitness.Std.Forms.VectorArithmetic\n"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--right-shift", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    module = "RightNarrow" if args.right_shift else "Resize"
    target = args.output or STD / f"Forms/VectorArithmetic/{module}.lean"
    source = generate(args.right_shift)
    source = lean_module_source(source)
    if args.check:
        assert target.read_text() == source
    else:
        target.write_text(source)


if __name__ == "__main__":
    main()
