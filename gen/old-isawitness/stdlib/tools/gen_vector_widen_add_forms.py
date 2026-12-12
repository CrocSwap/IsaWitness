#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
"""Generate exact signed/unsigned long and wide vector add/subtract witnesses."""

from argparse import ArgumentParser
from pathlib import Path

from gen_reg_data import Field, HEADER, STD, encoding, inventory
from simd_route_binding import adapter

from module_header import module_renderer

lean_module_source = module_renderer(
    "dst", "encode_inj", "encode_mask", "encode_onto", "exec", "high", "model", "right",
    "selected", "src",
)

OUTPUT = STD / "Forms/VectorArithmetic/WidenAddForms.lean"


def emit(name, shape, unsigned, root, sites, subtract=None):
    form = f"{name.lower()}_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_{shape}"
    root = f"WidenAdd.{root}"
    op = int(bool(subtract))
    controls = "" if subtract is None else f" {str(bool(subtract)).lower()} {str(bool(unsigned)).lower()}"
    sites = ", ".join(map(str, sites))
    mask, value, see = inventory(form)
    fields = (Field("q", 30, 1), Field("size", 22, 2), Field("rm", 16, 5),
              Field("rn", 5, 5), Field("rd", 0, 5))
    args = ((0, 5, "rd"), (5, 5, "rn"), (13, 1, None),
            (16, 5, "rm"), (22, 2, "size"), (29, 1, None), (30, 1, "q"))
    raw = encoding(form, mask, value, fields)
    bound = adapter(form, args, fields=fields)
    return f"""
namespace IsaWitness.Std.Forms.VectorArithmetic.{name}

{raw}
{bound}
private def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
private def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩
private def right (x : Fields) : Fin 32 := ⟨x.rm.toNat, x.rm.isLt⟩
private def high (x : Fields) : Bool := x.q == 1#1

private def selected (x : Fields) : Option (Layout false) := PairSpec.wideningLayout false x.size

private noncomputable def model (x : Fields) : SailM Unit :=
  PairSpec.body (selected x)
    (fun l => {root}.model l{controls} (high x) (dst x) (src x) (right x))

private def exec : BtiStep.ExecSpec Fields :=
  PairSpec.exec selected dst (fun _ _ => 128) (fun _ _ => [{sites}])
    (fun x l => {root}.value l{controls} (high x) (src x) (right x))
    (fun x l => {root}.value_reads l{controls} (high x) (src x) (right x))

private theorem exec_eq : ReadyBtiStep.ExecEq model exec :=
  PairSpec.exec_eq selected dst (fun _ _ => 128) (fun _ _ => [{sites}])
    (fun x l => {root}.value l{controls} (high x) (src x) (right x))
    (fun x l => {root}.value_reads l{controls} (high x) (src x) (right x))
    (fun x l => {root}.model l{controls} (high x) (dst x) (src x) (right x))
    (fun _ _ => dataSize_legal true)
    (fun x l => {root}.model_run l{controls} (high x) (dst x) (src x) (right x))

private theorem parts (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  have bound : x.toNat < 2 := x.isLt
  have possible : x.toNat = 0 ∨ x.toNat = 1 := by omega
  simpa only [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow] using possible

private theorem sizes (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  have bound : x.toNat < 4 := x.isLt
  have possible : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 := by omega
  simpa only [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow] using possible

private theorem decodeFields (x : Fields) (s : State) :
    decode_{form} x.rd x.rn {op}#1 x.rm x.size {unsigned}#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases x with ⟨q, size, rm, rn, rd⟩
  rcases sizes size with rfl | rfl | rfl | rfl
  all_goals rcases parts q with rfl | rfl
  all_goals
    simp (config := {{decide := true}}) only [decode_{form}, model, selected, PairSpec.wideningLayout,
      PairSpec.layout, PairSpec.body, high, dst, src, right, {root}.model, Layout.bits, Layout.lanes, Layout.pairs,
      dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat, bind, EStateM.bind] <;> rfl

theorem decode_eq : RangedBtiStep.DecodeEq encode model form [] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  exact decodeFields x {{ s with regs := Register.SEE.set {see} s.regs }}

noncomputable def spec : FormSpec form :=
  BtiStep.spec exec [] encode encode_mask encode_inj (fun w h _ => encode_onto w h) (by decide) rfl

theorem step : StepTheorem spec := ReadyBtiStep.spec_step decode_eq exec_eq

noncomputable def effects : FormEffects spec where
  writes := userLocs ++ [.bInt .SEE]
  writes_ok := by simd_effects_cases
  calls := [.fpAccessTrap, .takeException, .branchTargetException]
  calls_ok := by simd_effects_cases
  choices := [514, 721, 137, 6]
  choices_ok := by simd_effects_cases
  raises := true
  raises_ok impossible := Bool.noConfusion impossible

noncomputable def witness : FormWitness form where
  spec := spec
  step := step
  effects := effects

#isaw_lint spec
#print axioms step
#print axioms witness

end IsaWitness.Std.Forms.VectorArithmetic.{name}
"""


def generate():
    sources = (
        emit("Saddl", "long", 0, "LongSigned", [4752, 4753, 4754, 4755]),
        emit("Uaddw", "wide", 1, "WideUnsigned", [4756, 4757, 4758, 4759]),
        *(emit(name, "long", unsigned, "Long", [4752, 4753, 4754, 4755], subtract)
          for name, unsigned, subtract in (("Ssubl", 0, True), ("Uaddl", 1, False), ("Usubl", 1, True))),
        *(emit(name, "wide", unsigned, "Wide", [4756, 4757, 4758, 4759], subtract)
          for name, unsigned, subtract in (("Saddw", 0, False), ("Ssubw", 0, True), ("Usubw", 1, True))),
    )
    return HEADER + """
import IsaWitness.Std.Decode.SimdSegments
import IsaWitness.Std.Forms.VectorArithmetic.PairSpec
import IsaWitness.Std.Forms.VectorArithmetic.WidenAdd
import IsaWitness.Std.UserView.SimdEffectsAuto

/-! Exact SIMD long and wide addition and subtraction. Generated by `tools/gen_vector_widen_add_forms.py`. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.SimdSegments
open IsaWitness.Std.Forms.VectorLogical IsaWitness.Std.Forms.VectorPermute
open IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

""" + "".join(sources)



def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=OUTPUT)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    result = generate()
    result = lean_module_source(result)
    if args.check:
        assert args.output.read_text() == result, args.output
    else:
        args.output.write_text(result)


if __name__ == "__main__":
    main()
