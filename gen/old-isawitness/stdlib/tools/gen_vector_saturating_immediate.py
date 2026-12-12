#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
"""Generate saturating immediate-left forms with the ordered pre-decode draws."""

from argparse import ArgumentParser
import re

from gen_reg_data import Field, HEADER, MODEL, STD
from gen_vector_compare_forms import new_effects
from gen_vector_saturating_narrow import FORM_HEADER, emit_binding

from module_header import module_renderer

lean_module_source = module_renderer(
    "amount", "body", "body_reads", "decodeDraws", "dst", "encode_inj", "encode_mask",
    "encode_onto", "exec", "hiSize", "laneWidth", "selected", "src",
    helper_scope="SaturatingImmediateForms", scoped_helpers=('amount', 'hiSize', 'laneWidth'),
)

OUTPUT = STD / "Forms/VectorArithmetic/SaturatingImmediateForms.lean"


def decode_sites(form):
    for shard in ("M1072.lean", "M1073.lean"):
        source = MODEL.with_name(shard).read_text()
        if f"def decode_{form} " in source:
            body = source.split(f"def decode_{form} ", 1)[1].split("\n\n\n", 1)[0]
            sites = re.findall(r"occLabel (\d+)", body)
            assert len(sites) == 2, (form, sites)
            return ", ".join(sites)
    raise ValueError(form)


def emit(name, scalar):
    reg = "_imm" if name != "Sqshlu" else ""
    label = name + ("ImmediateScalar" if scalar else "ImmediateVector")
    route = "sisd" if scalar else "simd"
    form = f"{name.lower()}_advsimd{reg}_aarch64_instrs_vector_shift_left_sat_{route}"
    row = re.findall(rf"^  \| \.«{form}» => (.+)$", (STD / "Inventory.lean").read_text(), re.M)
    mask, value = (int(item.removesuffix("#32"), 16) for item in row[1:3])
    see, reserved = int(row[3]), row[5]
    sites = decode_sites(form)
    fields = [Field("rd", 0, 5), Field("rn", 5, 5), Field("immb", 16, 3), Field("immh", 19, 4)]
    args = [(0, 5, "rd"), (5, 5, "rn"), (12, 1, None), (16, 3, "immb"), (19, 4, "immh"), (29, 1, None)]
    lo = str((value >> 12) & 1)
    hi = str((value >> 29) & 1)
    if not scalar:
        fields.append(Field("q", 30, 1))
        args.append((30, 1, "q"))
    binding = emit_binding(form, fields, args, mask, value, see, reserved)
    width = "8 <<< (hiSize hi).toNat" if scalar else "dataSize (q == 1#1)"
    qtype = "" if scalar else " (q : BitVec 1)"
    q = "" if scalar else " q"
    xq = "" if scalar else " x.q"
    geom = ("some (LaneShape.scalar (hiSize hi))" if scalar else
            "(Layout.fromEncoding (hiSize hi) (q == 1#1)).map LaneShape.vector")
    sat = {"Sqshl": "false false", "Sqshlu": "false true", "Uqshl": "true true"}[name]
    nz = "" if scalar else " (hnz : hi ≠ 0#4)"
    xnz = "" if scalar else " (immh_ne_zero x)"
    size_cases = "\n".join("  · exact False.elim (hnz rfl)" for _ in range(0 if scalar else 1))
    qcases = "" if scalar else "  all_goals rcases Regime.bit1_cases q with rfl | rfl\n"
    widths = ", ".join(f"width{i}" for i in range(1, 16))
    onto = "(fun w h _ => encode_onto w h)" if scalar else "encode_onto"
    return f"""
namespace {label}

{binding}
private def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
private def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩

private def selected (hi : BitVec 4){qtype} : Option (LaneShape ({width})) :=
  if hi == 0#4 then none else {geom}

private def decodeDraws (hi : BitVec 4){qtype} : List Nat :=
  if (selected hi{q}).isSome then [{sites}] else []

private noncomputable def modelFor (hi : BitVec 4) (lo : BitVec 3){qtype} (d n : Fin 32) : SailM Unit :=
  match selected hi{q} with
  | none => sailThrow (.Error_Undefined ())
  | some g => SatImmediateLeft.model g (amount hi lo) {sat} d n

private noncomputable def model (x : Fields) : SailM Unit :=
  modelFor x.immh x.immb{xq} (dst x) (src x)

private def exec : BtiStep.ExecSpec Fields :=
  SaturatingResult.guardedExec (fun x : Fields => selected x.immh{xq}) dst
    (fun x g => SatImmediateLeft.sites g (amount x.immh x.immb) {sat})
    (fun x g => SatImmediateLeft.value g (amount x.immh x.immb) {sat} (src x))
    (fun x g => SatImmediateLeft.value_reads g (amount x.immh x.immb) {sat} (src x))

private theorem exec_eq : ReadyBtiStep.ExecEq model exec := by
  intro x s ready
  cases eq : selected x.immh{xq} with
  | none => simp only [model, modelFor, exec, SaturatingResult.guardedExec, eq]; rfl
  | some g =>
    simp only [model, modelFor, exec, SaturatingResult.guardedExec, eq]
    exact SaturatingResult.result_run g.legal
      (SatImmediateLeft.model_run g (amount x.immh x.immb) {sat} (dst x) (src x)) s ready

private theorem decodeFields (d n : BitVec 5) (hi : BitVec 4) (lo : BitVec 3){qtype}{nz} (s : State) :
    decode_{form} d n {lo}#1 lo hi {hi}#1{q} s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => modelFor hi lo{q} ⟨d.toNat, d.isLt⟩ ⟨n.toNat, n.isLt⟩)
        (BtiStep.bumpsState (decodeDraws hi{q}) s) := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases highCases hi with {' | '.join('rfl' for _ in range(16))}
{size_cases}
{qcases}  all_goals
    simp (config := {{decide := true}}) only [decode_{form}, decodeDraws, selected, hiSize, modelFor, amount,
      LaneShape.scalar, LaneShape.vector, SatImmediateLeft.model, Layout.fromEncoding, Layout.bits,
      Layout.lanes, Layout.pairs, dataSize, Option.map, Option.isSome, BitVec.reduceBEq,
      ArmFull.assert, PreSail.assert, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat,
      bind, EStateM.bind, pure, EStateM.pure, Functor.map, EStateM.map,
      occLabel_run, PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      BtiStep.bumpsState, List.foldl_cons, List.foldl_nil, laneWidth, {widths}] <;> rfl

private def body (bti : Bool) (x : Fields) : Prog :=
  BtiStep.bumps (decodeDraws x.immh{xq}) (EodCases.eodW bti (exec.prog x))

private theorem body_reads (bti : Bool) (x : Fields) : (body bti x).Reads exec.reads :=
  BtiStep.bumps_reads _ _ (EodCases.eodW_reads exec.bti_reads bti (exec.prog_reads x))

theorem decode_eq : EodCases.DecodeEq form encode body [] := by
  intro bti real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  let t : State := {{s with regs := Register.SEE.set {see} s.regs}}
  let u := BtiStep.bumpsState (decodeDraws x.immh{xq}) t
  have cfg : ReadyBtiStep.ExecutionConfig u.regs :=
    ReadyBtiStep.preparedConfig ready {see} (decodeDraws x.immh{xq})
  have hbU : featureAt u.regs .FEAT_BTI = bti := by
    change featureAt (BtiStep.bumpsState (decodeDraws x.immh{xq}) t).regs .FEAT_BTI = bti
    rw [BtiStep.bumpsState_regs]
    exact hb
  rw [decodeFields x.rd x.rn x.immh x.immb{xq}{xnz} t]
  change EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) u = (body bti x).run t
  simp only [body, BtiStep.run_bumps]
  exact EodCases.eod_bind bti _ _ u hbU cfg.aarch64 cfg.aa64el0 (exec_eq x u cfg)

noncomputable def spec : FormSpec form :=
  EodCases.spec body [] exec.reads body_reads encode encode_mask encode_inj {onto} (by decide) rfl

theorem step : StepTheorem spec := EodCases.spec_step decode_eq

#isaw_lint spec
#print axioms step
{new_effects()}
end {label}
"""


def generate():
    header = FORM_HEADER.replace("SaturatingNarrow\n", "SaturatingArithmetic\n")
    header = header.replace("Exact saturating extract and narrowing shift forms", "Exact saturating immediate left shifts")
    header = header.replace("gen_vector_saturating_narrow.py", "gen_vector_saturating_immediate.py")
    header = header.replace("open SaturatingNarrow (Geometry Placement)\n", "")
    header = header.split("private def amount", 1)[0]
    header += """private def amount (hi : BitVec 4) (lo : BitVec 3) : Int :=
  ((hi +++ lo).toNat : Int) - laneWidth hi

"""
    vals = " ∨ ".join(f"hi.toNat = {i}" for i in range(16))
    cases = " ∨ ".join(f"hi = {i}#4" for i in range(16))
    header += f"""private theorem highCases (hi : BitVec 4) : {cases} := by
  have bound := hi.isLt
  have values : {vals} := by omega
  simpa only [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow] using values

"""
    header += "\n".join(
        f"private theorem width{i} : _shl_int_general 8 (HighestSetBit {i}#4) = {1 << (i.bit_length() + 2)} := by decide +kernel"
        for i in range(1, 16))
    return HEADER + header + "".join(emit(name, scalar) for name in ("Sqshl", "Sqshlu", "Uqshl")
                                     for scalar in (True, False)) + "\nend IsaWitness.Std.Forms.VectorArithmetic\n"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    source = generate()
    source = lean_module_source(source)
    if args.check:
        assert OUTPUT.read_text() == source
    else:
        OUTPUT.write_text(source)


if __name__ == "__main__":
    main()
