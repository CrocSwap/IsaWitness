#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
"""Generate the exact scalar-free lane semantics of SADDL and UADDW."""

from argparse import ArgumentParser
from pathlib import Path
from textwrap import dedent
import re

from gen_reg_data import HEADER, MODEL, STD

from module_header import module_renderer

lean_module_source = module_renderer(
    "first", "laneValue", "packedResult", "second", "signedSum",
)

OUTPUT = STD / "Forms/VectorArithmetic/WidenAdd.lean"


def variant(wide):
    name = "execute_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_" + ("wide" if wide else "long")
    frozen = MODEL.with_name("M0967.lean").read_text().split(f"def {name} ", 1)[1]
    source = frozen.split("\n  (V_set", 1)[0]
    sites = re.findall(r"← occLabel (\d+)", source)
    seed_site, first_site, second_site, sum_site = sites
    namespace = "Wide" if wide else "Long"
    legacy_namespace = "WideUnsigned" if wide else "LongSigned"
    legacy_unsigned = "true" if wide else "false"
    left_bits = "128" if wide else "64"
    left_model_bits = "(2 * datasize)" if wide else "datasize"
    left_size = "(2 * l.bits)" if wide else "l.bits"
    left_fit = "doubledBound l i hi" if wide else "l.srcBound i hi"
    left_read = "readV n 128 r" if wide else "Parts.read high n r"
    raw_left_read = "V_read n.val 128" if wide else "Vpart_read n.val high.toNat 64"
    left_run = "readV_run n 128 (dataSize_legal true)" if wide else "Parts.read_run high n"
    loop = dedent(source.split("  let (element1, element2, result, sum) ← ", 1)[1])
    # Both width checks are syntactically exact when datasize is fixed; the cast equality is proved below.
    body = dedent(loop.rsplit("(pure loop_vars)", 1)[0].split("loop_vars ← do\n", 1)[1]).rstrip()
    body = body.replace("Elem_read operand1 e", "Elem_read operand1 i").replace("Elem_read operand2 e", "Elem_read operand2 i")
    body = body.replace("Elem_set result e", "Elem_set result i").replace("BitVec (2 * datasize)", "BitVec 128")
    read_bridge = """
  have leftAction :
      (((Sail.BitVec.castWidth (m := 2 * l.bits)) <$>
        Elem_read a (i : Int) (Sail.Int.toNatChecked (2 * (l.bits : Int)))) : SailM _) s =
      .ok (element a i (2 * l.bits)) s := by
    have exactLeft : Elem_read a (i : Int) (Sail.Int.toNatChecked (2 * (l.bits : Int))) s =
        .ok (Sail.BitVec.castWidth (element a i (2 * l.bits))) s := by
      cases l <;> exact left
    simp only [Functor.map, EStateM.map, exactLeft]
    cases l <;> rfl
  have rightAction :
      (((Sail.BitVec.castWidth (m := l.bits)) <$> Elem_read b (i : Int) l.bits) : SailM _) s =
      .ok (element b i l.bits) s := by
    simp only [Functor.map, EStateM.map, bRead, Sail.BitVec.castWidth_eq]
""" if wide else ""
    read_steps = "leftAction, rightAction" if wide else "Functor.map, EStateM.map, left, bRead"
    return f"""
namespace {namespace}

private def first (l : Layout false) (is_unsigned : Bool) (v : BitVec {left_bits}) (i : Nat) : Int :=
  extendedLane is_unsigned (element v i {left_size})

private def second (l : Layout false) (is_unsigned : Bool) (v : BitVec 64) (i : Nat) : Int :=
  extendedLane is_unsigned (element v i l.bits)

private def signedSum (sub_op : Bool) (a b : Int) : Int := if sub_op then a - b else a + b

private def laneValue (l : Layout false) (sub_op is_unsigned : Bool) (a : BitVec {left_bits}) (b : BitVec 64) (i : Nat) :
    BitVec (2 * l.bits) :=
  lowBits (2 * l.bits) (signedSum sub_op (first l is_unsigned a i) (second l is_unsigned b i))

private noncomputable def laneBody (esize : Nat) (sub_op is_unsigned : Bool) (operand1 : BitVec {left_bits}) (operand2 : BitVec 64)
    (i : Int) (acc : Int × Int × BitVec 128 × Int) :
    SailM (ForInStep (Int × Int × BitVec 128 × Int)) := do
  let (_, _, result, _) := acc
  let next ← do
{chr(10).join("    " + line for line in body.splitlines())}
  pure (.yield next)

private def laneStep (l : Layout false) (sub_op is_unsigned : Bool) (a : BitVec {left_bits}) (b : BitVec 64) (i : Nat)
    (acc : Int × Int × BitVec 128 × Int) : Int × Int × BitVec 128 × Int :=
  (first l is_unsigned a i, second l is_unsigned b i,
    insert acc.2.2.1 i (2 * l.bits) (laneValue l sub_op is_unsigned a b i),
    signedSum sub_op (first l is_unsigned a i) (second l is_unsigned b i))

private theorem laneBody_run (l : Layout false) (sub_op is_unsigned : Bool) (a : BitVec {left_bits}) (b : BitVec 64)
    (i : Nat) (hi : i < l.lanes) (acc : Int × Int × BitVec 128 × Int) (s : State) :
    laneBody l.bits sub_op is_unsigned a b i acc s = .ok (.yield (laneStep l sub_op is_unsigned a b i acc)) s := by
  have left := element_run a i {left_size} ({left_fit}) s
  have bRead := element_run b i l.bits (l.srcBound i hi) s
{read_bridge}  rcases acc with ⟨oldA, oldB, seed, oldSum⟩
  have write := insert_run seed i (2 * l.bits) (laneValue l sub_op is_unsigned a b i) (doubledBound l i hi) s
  simp only [laneBody, bind, EStateM.bind, {read_steps},
    Sail.BitVec.castWidth_eq, extendedLane_run l.width_pos, extendedLane_run (doubledPositive l),
    Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure]
  have lane :
      (Sail.BitVec.castWidth (integer_subrange (signedSum sub_op (first l is_unsigned a i) (second l is_unsigned b i))
        (2 * (l.bits : Int) - 1) 0) : BitVec (Sail.Int.toNatChecked (2 * (l.bits : Int)))) =
      Sail.BitVec.castWidth (laneValue l sub_op is_unsigned a b i) := by
    cases l <;> rfl
  have writeCast :
      Elem_set seed (i : Int) (Sail.Int.toNatChecked (2 * (l.bits : Int)))
        (Sail.BitVec.castWidth (laneValue l sub_op is_unsigned a b i)) s =
        Elem_set seed (i : Int) (2 * l.bits) (laneValue l sub_op is_unsigned a b i) s := by
    cases l <;> rfl
  simp only [signedSum, first, second] at lane
  rw [lane, writeCast, write]
  rfl

private noncomputable def loop (datasize esize : Nat) (elements : Int) (sub_op is_unsigned : Bool)
    (operand1 : BitVec {left_model_bits}) (operand2 : BitVec datasize)
    (element1 element2 : Int) (result : BitVec (2 * datasize)) (sum : Int) :
    SailM (Int × Int × BitVec (2 * datasize) × Int) :=
{chr(10).join("  " + line for line in loop.splitlines())}

private def packedResult (l : Layout false) (sub_op is_unsigned : Bool) (a : BitVec {left_bits}) (b : BitVec 64) : BitVec 128 :=
  (List.range' 0 l.lanes).foldl (fun r i => insert r i (2 * l.bits) (laneValue l sub_op is_unsigned a b i)) 0

private theorem loop_run (l : Layout false) (sub_op is_unsigned : Bool) (a : BitVec {left_bits}) (b : BitVec 64)
    (priorA priorB : Int) (seed : BitVec 128) (priorSum : Int) (s : State) :
    (do let (_, _, result, _) ← loop 64 l.bits l.lanes sub_op is_unsigned a b priorA priorB seed priorSum
        pure result : SailM (BitVec 128)) s = .ok (packedResult l sub_op is_unsigned a b) s := by
  change EStateM.bind (EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds l.lanes) (priorA, priorB, seed, priorSum) (laneBody l.bits sub_op is_unsigned a b))
    (fun v => pure v)) (fun v => pure v.2.2.1) s = _
  simp only [EStateM.bind, RangeFold.run _ _ _ (laneBody_run l sub_op is_unsigned a b), pure, EStateM.pure]
  rw [fold_project (List.range' 0 l.lanes)
    (fun v : Int × Int × BitVec 128 × Int => v.2.2.1)
    (fun acc i => laneStep l sub_op is_unsigned a b i acc) (fun r i => insert r i (2 * l.bits) (laneValue l sub_op is_unsigned a b i))
    (by intros; rfl)]
  simp only [packedResult, insert_aligned _ _ _ (doubledPositive l)]
  exact congrArg (fun bits => EStateM.Result.ok bits s)
    (fold_seed (laneValue l sub_op is_unsigned a b) (doubledPositive l) (doubledCovers l) seed 0)

def value (l : Layout false) (sub_op is_unsigned : Bool) (high : Bool) (n m : Fin 32) (r : Regs) : BitVec 128 :=
  packedResult l sub_op is_unsigned ({left_read}) (Parts.read high m r)

theorem value_reads (l : Layout false) (sub_op is_unsigned : Bool) (high : Bool) (n m : Fin 32) :
    ReadsRegs VectorResult.reads (value l sub_op is_unsigned high n m) := by
  intro r r' h
  have hn := agree_Z h n (VectorResult.reads_z n)
  have hm := agree_Z h m (VectorResult.reads_z m)
  cases high <;> simp [value, Parts.read, readV, hn, hm]

noncomputable def model (l : Layout false) (sub_op is_unsigned : Bool) (high : Bool) (d n m : Fin 32) : SailM Unit :=
  {name} d.val 64 l.lanes l.bits m.val n.val high.toNat sub_op is_unsigned

private theorem write_loop (l : Layout false) (sub_op is_unsigned : Bool) (d : Fin 32) (a : BitVec {left_bits}) (b : BitVec 64)
    (priorA priorB : Int) (seed : BitVec 128) (priorSum : Int) (s : State) :
    (do let (_, _, v, _) ← loop 64 l.bits l.lanes sub_op is_unsigned a b priorA priorB seed priorSum
        V_set d.val 128 v : SailM Unit) s = V_set d.val 128 (packedResult l sub_op is_unsigned a b) s := by
  have h := loop_run l sub_op is_unsigned a b priorA priorB seed priorSum s
  cases computed : loop 64 l.bits l.lanes sub_op is_unsigned a b priorA priorB seed priorSum s with
  | error e t => simp [bind, EStateM.bind, computed] at h
  | ok v t =>
    simp only [bind, EStateM.bind, computed, pure, EStateM.pure] at h
    have val := (EStateM.Result.ok.inj h).1
    have state := (EStateM.Result.ok.inj h).2
    subst t
    simp only [bind, EStateM.bind, computed, val]

private noncomputable def phases (l : Layout false) (sub_op is_unsigned : Bool) (high : Bool) (d n m : Fin 32) : SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let a ← Sail.BitVec.castWidth (m := {left_bits}) <$> ({raw_left_read})
  let b ← Sail.BitVec.castWidth (m := 64) <$> Vpart_read m.val high.toNat 64
  let seed ← Sail.BitVec.castWidth (m := 128) <$> undefined_bitvector_at (← occLabel {seed_site}) 128
  let priorA ← undefined_int_at (← occLabel {first_site}) ()
  let priorB ← undefined_int_at (← occLabel {second_site}) ()
  let priorSum ← undefined_int_at (← occLabel {sum_site}) ()
  let (_, _, v, _) ← loop 64 l.bits l.lanes sub_op is_unsigned a b priorA priorB seed priorSum
  V_set d.val 128 v

theorem model_run (l : Layout false) (sub_op is_unsigned : Bool) (high : Bool) (d n m : Fin 32) :
    VectorResult.ResultEquation (model l sub_op is_unsigned high d n m) [{', '.join(sites)}] d (value l sub_op is_unsigned high n m) := by
  intro s
  rw [show model l sub_op is_unsigned high d n m = phases l sub_op is_unsigned high d n m from rfl]
  cases h : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, h]
  | ok checked t =>
    simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, h, Functor.map, EStateM.map,
      {left_run}, Parts.read_run high m, Sail.BitVec.castWidth_eq,
      occLabel_run, PreSail.undefined_bitvector_at, PreSail.undefined_int_at, PreSail.chooseAt,
      get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
      BtiStep.bumpsState, List.foldl, value]
    exact write_loop l sub_op is_unsigned d _ _ _ _ _ _ _

#print axioms model_run
end {namespace}

namespace {legacy_namespace}

abbrev value (l : Layout false) := {namespace}.value l false {legacy_unsigned}

theorem value_reads (l : Layout false) (high : Bool) (n m : Fin 32) :
    ReadsRegs VectorResult.reads (value l high n m) :=
  {namespace}.value_reads l false {legacy_unsigned} high n m

noncomputable abbrev model (l : Layout false) := {namespace}.model l false {legacy_unsigned}

theorem model_run (l : Layout false) (high : Bool) (d n m : Fin 32) :
    VectorResult.ResultEquation (model l high d n m) [{', '.join(sites)}] d (value l high n m) :=
  {namespace}.model_run l false {legacy_unsigned} high d n m

#print axioms model_run
end {legacy_namespace}
"""


def generate():
    return HEADER + """
import IsaWitness.Std.Forms.VectorArithmetic.LongReduce
import IsaWitness.Std.Forms.VectorArithmetic.Parts

/-! Exact signed and unsigned long and wide additions and subtractions. Generated by tools/gen_vector_widen_add.py. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.VectorLogical IsaWitness.Std.Forms.VectorPermute
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.VectorArithmetic.WidenAdd

private theorem doubledCovers (l : Layout false) : l.lanes * (2 * l.bits) = 128 := by
  have covers : l.lanes * l.bits = 64 := l.covers
  rw [Nat.mul_left_comm, covers]

private theorem doubledBound (l : Layout false) (i : Nat) (hi : i < l.lanes) :
    (i + 1) * (2 * l.bits) ≤ 128 := by
  rw [← doubledCovers l]
  exact Nat.mul_le_mul_right _ hi

private theorem doubledPositive (l : Layout false) : 0 < 2 * l.bits := by
  have h := l.width_pos
  omega

private theorem scale (l : Layout false) :
    Sail.Int.toNatChecked (2 * (l.bits : Int)) = 2 * l.bits := by
  cases l <;> rfl
""" + variant(False) + variant(True) + "\nend IsaWitness.Std.Forms.VectorArithmetic.WidenAdd\n"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--output", type=Path, default=OUTPUT)
    args = parser.parse_args()
    result = generate()
    result = lean_module_source(result)
    if args.check:
        assert args.output.read_text() == result, args.output
    else:
        args.output.write_text(result)


if __name__ == "__main__":
    main()
