#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
"""Generate the remaining SIMD single-lane and replicate structure forms."""

from argparse import ArgumentParser
from pathlib import Path
import re

from gen_ldst_routes import arms, segment_paths
from gen_reg_data import Field, HEADER, MODEL, STD, encoding, inventory
from module_header import module_renderer
from simd_route_binding import adapter

OUTPUT = STD / "Forms/SimdStructure/SingleStructureRest.lean"
PROFILE_ROWS = (
    ('Ld1LanePost', 'ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc', 4339, 'M1357', None),
    ('Ld1Replicate', 'ld1r_advsimd_aarch64_instrs_memory_vector_single_no_wb', 4340, 'M1357', 484),
    ('Ld1ReplicatePost', 'ld1r_advsimd_aarch64_instrs_memory_vector_single_post_inc', 4341, 'M1357', 485),
    ('Ld2Lane', 'ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb', 4342, 'M1357', None),
    ('Ld2LanePost', 'ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc', 4343, 'M1357', None),
    ('Ld2Replicate', 'ld2r_advsimd_aarch64_instrs_memory_vector_single_no_wb', 4344, 'M1358', 488),
    ('Ld2ReplicatePost', 'ld2r_advsimd_aarch64_instrs_memory_vector_single_post_inc', 4345, 'M1358', 489),
    ('Ld3Lane', 'ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb', 4346, 'M1358', None),
    ('Ld3LanePost', 'ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc', 4347, 'M1358', None),
    ('Ld3Replicate', 'ld3r_advsimd_aarch64_instrs_memory_vector_single_no_wb', 4348, 'M1358', 492),
    ('Ld3ReplicatePost', 'ld3r_advsimd_aarch64_instrs_memory_vector_single_post_inc', 4349, 'M1358', 493),
    ('Ld4Lane', 'ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb', 4350, 'M1358', None),
    ('Ld4LanePost', 'ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc', 4351, 'M1359', None),
    ('Ld4Replicate', 'ld4r_advsimd_aarch64_instrs_memory_vector_single_no_wb', 4352, 'M1359', 496),
    ('Ld4ReplicatePost', 'ld4r_advsimd_aarch64_instrs_memory_vector_single_post_inc', 4353, 'M1359', 497),
    ('St1Lane', 'st1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb', 4354, 'M1359', None),
    ('St2Lane', 'st2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb', 4356, 'M1359', None),
    ('St2LanePost', 'st2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc', 4357, 'M1359', None),
    ('St3Lane', 'st3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb', 4358, 'M1360', None),
    ('St3LanePost', 'st3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc', 4359, 'M1360', None),
    ('St4Lane', 'st4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb', 4360, 'M1360', None),
    ('St4LanePost', 'st4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc', 4361, 'M1360', None),
)

lean_module_source = module_renderer("encode_inj", "encode_mask", "encode_onto", "program_effects")

PRELUDE = """
import IsaWitness.Std.Decode.LdstSegments
import IsaWitness.Std.Forms.SimdStructure.Decode
import IsaWitness.Std.Kit.LoadStore.SIMDSingleStructureN
import IsaWitness.Std.Kit.BtiEffects

/-! Remaining SIMD single-lane and replicate structure transfer forms. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.LdstKit
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.LdstSegments
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.Std.Forms.SimdStructure

private abbrev RawSingleExec :=
  Nat → Nat → Int → Int → MemOp → Nat → Bool → Bool → Nat → Nat → Bool → Bool → SailM Unit

namespace SingleStructureRest

noncomputable def rangedEffects {F : Type} {f : Form} (E : BtiStep.ExecSpec F)
    (ks : List Nat) (enc : F → BitVec 32) {em ei eo floor hidx hfl}
    (ws : List Loc) (hw : ∀ x, (E.prog x).Writes ws)
    (cs : List CallKind) (hc : ∀ x, (E.prog x).Calls cs)
    (chs : List Nat) (hch : ∀ x, (E.prog x).ChoiceSites chs) :
    FormEffects (RangedBtiStep.spec (f := f) E ks enc em ei eo floor hidx hfl) where
  writes := .bInt .SEE :: ws
  writes_ok := by
    intro c member real _ x
    have hx := BtiStep.writes_mono (fun _ hl => List.mem_cons_of_mem (.bInt .SEE) hl) (hw x)
    change c ∈ BtiStep.cases E f.seeIndex ks at member
    rcases BtiStep.mem_cases member with rfl | rfl
    · exact .setRegs (BtiStep.see_in ws) (BtiStep.bumps_writes ks hx)
    · exact .setRegs (BtiStep.see_in ws) (BtiStep.bumps_writes ks (.test (.call fun _ => hx) hx))
  calls := .branchTargetException :: cs
  calls_ok := by
    intro c member real _ x
    have hx := BtiStep.calls_mono (fun _ hk => List.mem_cons_of_mem CallKind.branchTargetException hk) (hc x)
    change c ∈ BtiStep.cases E f.seeIndex ks at member
    rcases BtiStep.mem_cases member with rfl | rfl
    · exact .setRegs (BtiStep.bumps_calls ks hx)
    · exact .setRegs (BtiStep.bumps_calls ks (.test (.call (fun _ => List.mem_cons_self) fun _ => hx) hx))
  choices := chs
  choices_ok := by
    intro c member real _ x
    change c ∈ BtiStep.cases E f.seeIndex ks at member
    rcases BtiStep.mem_cases member with rfl | rfl
    · exact .setRegs (BtiStep.bumps_choices ks (hch x))
    · exact .setRegs (BtiStep.bumps_choices ks (.test (.call fun _ => hch x) (hch x)))
  raises := true
  raises_ok impossible := Bool.noConfusion impossible

end SingleStructureRest

private theorem tagRN (r : BitVec 5) : ((r.toNat : Int) != 31) = (r.toNat != 31) := by
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne]
  omega

private theorem scale00 : ((Sail.BitVec.extractLsb (0#2 +++ 0#1) 2 1).toNat : Int) = 0 := rfl
private theorem scale01 : ((Sail.BitVec.extractLsb (1#2 +++ 0#1) 2 1).toNat : Int) = 1 := rfl
private theorem scale02 : ((Sail.BitVec.extractLsb (2#2 +++ 0#1) 2 1).toNat : Int) = 2 := rfl
private theorem scale03 : ((Sail.BitVec.extractLsb (3#2 +++ 0#1) 2 1).toNat : Int) = 3 := rfl
private theorem scale10 : ((Sail.BitVec.extractLsb (0#2 +++ 1#1) 2 1).toNat : Int) = 0 := rfl
private theorem scale11 : ((Sail.BitVec.extractLsb (1#2 +++ 1#1) 2 1).toNat : Int) = 1 := rfl
private theorem scale12 : ((Sail.BitVec.extractLsb (2#2 +++ 1#1) 2 1).toNat : Int) = 2 := rfl
private theorem scale13 : ((Sail.BitVec.extractLsb (3#2 +++ 1#1) 2 1).toNat : Int) = 3 := rfl

private theorem elementWidth0 : _shl_int_general 8 0 = 8 := by decide +kernel
private theorem elementWidth1 : _shl_int_general 8 1 = 16 := by decide +kernel
private theorem elementWidth2 : _shl_int_general 8 2 = 32 := by decide +kernel
private theorem elementWidth3 : _shl_int_general 8 3 = 64 := by decide +kernel
"""


def source_decode(slug, site, module):
    source = MODEL.with_name(module + ".lean").read_text()
    start = source.index("def decode_" + slug + " ")
    begin = source.index(" := do\n", start) + len(" := do\n")
    end = min(position for stop in ("\n\ndef ", "\nend ArmFull.Functions") if (position := source.find(stop, begin)) >= 0)
    body = source[begin:end].rstrip()
    assert body.count(f"occLabel {site}") == 1, slug
    message, = re.findall(r'"sail-inputs/[^"\n]+"' , body)
    body = body.replace(message, "assertLocation")
    return (body.replace(f"occLabel {site}", "occLabel site")
            .replace("execute_aarch64_instrs_memory_vector_single_no_wb", "exec")
            .replace("MemOp_LOAD", "MemOp.MemOp_LOAD")
            .replace("MemOp_STORE", "MemOp.MemOp_STORE")
            .replace("((Error_Undefined ()))", "(.Error_Undefined ())"), message)


def decoders():
    grouped = {}
    for _, slug, site, module, _ in PROFILE_ROWS:
        post = slug.endswith("post_inc")
        body, _ = source_decode(slug, site, module)
        assert body == grouped.setdefault(post, body), slug
    return "".join(
        f"\nprivate noncomputable def sourceDecode{'Post' if post else 'Base'}"
        f" (exec : RawSingleExec) (site : Nat) (assertLocation : String) (Rt Rn : BitVec 5)\n"
        f"    (size : BitVec 2) (S : BitVec 1) (opcode : BitVec 3)"
        f" {'(Rm : BitVec 5)' if post else '(o2 : BitVec 1)'} (R L Q : BitVec 1) : SailM Unit := do\n"
        f"{grouped[post]}\n"
        for post in (False, True)
    )


def emit(name, slug, site, module, floor, routes):
    mask, value, see = inventory(slug, floor=floor)
    post = slug.endswith("post_inc")
    load = slug.startswith("ld")
    replicate = "_advsimd_sngl_" not in slug
    count = int(slug[2])
    r, opc_low = (count - 1) & 1, (count - 1) >> 1
    assert ((value >> 21) & 1, (value >> 13) & 1) == (r, opc_low), slug
    if replicate:
        assert (value >> 14) & 3 == 3 and (value >> 12) & 1 == 0, slug
    fields = [Field("rt", 0, 5), Field("rn", 5, 5), Field("size", 10, 2), Field("q", 30, 1)]
    if post:
        fields.append(Field("rm", 16, 5))
    if not replicate:
        fields.extend((Field("s", 12, 1), Field("scale", 14, 2)))
    args = [(0, 5, "rt"), (5, 5, "rn"), (10, 2, "size"),
            (12, 1, None if replicate else "s"), (13, 3, None if replicate else "opcode"),
            (16, 5, "rm") if post else (16, 1, None),
            (21, 1, None), (22, 1, None), (30, 1, "q")]
    index, = (i for i, segment in enumerate(routes) if any(row[0] == see for row in segment))
    binding = adapter(slug, args, index, routes[index], floor=floor, fields=fields)
    binding = binding.replace("blocks (real := real)", "blocks").replace(" < 16", f" < {len(routes)}")
    binding = binding.replace("(restrictTop pinned", "(LdstRouting.restrictTop pinned")

    load_arg = str(load).lower()
    post_arg = str(post).lower()
    offset = "(some x.rm)" if post else "none"
    capture = "" if post else "let unused ← __UNKNOWN_integer (); "
    unused = "0" if post else "unused"
    decoder = "sourceDecodePost" if post else "sourceDecodeBase"
    _, location = source_decode(slug, site, module)
    suffix = f"{'x.rm' if post else '0#1'} {r}#1 {int(load)}#1 x.q"
    op = f"{6 + opc_low}#3" if replicate else "(opcode x)"
    s = "0#1" if replicate else "x.s"
    decode_args = f"x.rt x.rn x.size {s} {op} {suffix}"
    names = {"s": "s", "scale": "scale", "q": "q", "size": "size", "rm": "rm", "rn": "rn", "rt": "rt"}
    unpack = ", ".join(names[f.name] for f in sorted(fields, key=lambda f: -f.low))
    shape_cases = ([] if replicate else [
        "rcases Regime.bit2_cases scale with rfl | rfl | rfl | rfl",
        "rcases Regime.bit1_cases s with rfl | rfl",
    ]) + ["rcases Regime.bit2_cases size with rfl | rfl | rfl | rfl", "rcases Regime.bit1_cases q with rfl | rfl"]
    shape_tactic = " <;>\n    ".join(shape_cases)
    opcode = "" if replicate else f"def opcode (x : Fields) : BitVec 3 := x.scale +++ {opc_low}#1\n"
    scale = "3#2" if replicate else "x.scale"
    rep = f"""  | some (.replicate sz) =>
    exec sz.bits sz.lane.bits index m .MemOp_LOAD x.rn.toNat false true {count} x.rt.toNat
      (structureTag x.rn off) off.isSome
""" if load else ""
    sites = f"[{site}]" if post else f"[7, {site}]"
    kit = "BtiStep" if floor is None else "RangedBtiStep"
    decode_target = str(see) if floor is None else "form"
    floor_arg = "" if floor is None else str(floor) + " "
    descend = """  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s ready]""" if floor is None else f"""  intro real _ x pc s ready
  have lower : (Register.SEE.get s.regs <b {floor}) = false :=
    decide_eq_false (Int.not_lt.mpr (ready.seeGe {floor} rfl))
  rw [(binding x).dispatch real pc s lower (BtiStep.ready_see form s ready)]"""
    effects_constructor = "BtiStep.effects" if floor is None else "SingleStructureRest.rangedEffects"
    raises = " true (fun h => Bool.noConfusion h)" if floor is None else ""
    step = "MemStep.spec_step decode_eq program_run" if floor is None else "rangedMemStep decode_eq program_run"
    return f"""
namespace {name}

{encoding(slug, mask, value, fields)}
{binding}
{opcode}
def operands (x : Fields) : Option (SingleStructureFormat {load_arg}) :=
  singleStructureFormat {load_arg} {scale} x.size {s} x.q

noncomputable def model (x : Fields) : SailM Unit :=
  match operands x with
  | none => sailThrow (.Error_Undefined ())
  | some shape => singleStructureNModel {count} {load_arg} shape x.rn {offset} (target x.rt)

def program (x : Fields) : Prog :=
  match operands x with
  | none => .raise (fun _ => .Error_Undefined ())
  | some shape => singleStructureNProg {count} {load_arg} shape x.rn {offset} (target x.rt)

private noncomputable def rawModel (exec : RawSingleExec) (x : Fields) (unused index : Int) : SailM Unit :=
  let off : Option (BitVec 5) := {offset}
  let quad := x.q == 1#1
  let m := off.elim unused (fun rm => (rm.toNat : Int))
  match operands x with
  | none => sailThrow (.Error_Undefined ())
  | some (.lane width lane) =>
    exec (StructureSize.bits ⟨quad, width⟩) width.bits lane.val m (structureOp {load_arg}) x.rn.toNat
      false false {count} x.rt.toNat (structureTag x.rn off) off.isSome
{rep}
private theorem decodeShape (exec : RawSingleExec) (x : Fields) :
    {decoder} exec {site} {location} {decode_args} =
      (do {capture}let index ← undefined_int_at (← occLabel {site}) ()
          __ArmCertEndOfDecode (); rawModel exec x {unused} index : SailM Unit) := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases x with ⟨{unpack}⟩
  {shape_tactic} <;>
    simp (config := {{decide := true}}) only [{decoder}, {'opcode, ' if not replicate else ''}operands,
      rawModel, singleStructureFormat, structureOp, structureTag, Option.isSome_none, Option.isSome_some,
      Option.elim, StructureSize.bits, StructureLaneSize.bits, StructureLaneSize.bytes, ArmFull.assert,
      PreSail.assert, bind_assoc, pure_bind, Bool.true_eq, Bool.false_eq_true, Bool.false_or,
      Bool.true_or, ↓reduceIte, nat, tagRN, elementWidth0, elementWidth1, elementWidth2, elementWidth3,
      scale00, scale01, scale02, scale03, scale10, scale11, scale12, scale13,
      dite_true, dite_false] <;> rfl

private theorem raw_eq (x : Fields) (unused index : Int) :
    rawModel execute_aarch64_instrs_memory_vector_single_no_wb x unused index = model x := by
  cases shape : operands x with
  | none => simp only [rawModel, model, shape]
  | some sh =>
    rw [show rawModel execute_aarch64_instrs_memory_vector_single_no_wb x unused index =
      singleRawNModel {count} (x.q == 1#1) {load_arg} sh x.rn {offset} (target x.rt) unused index by
        cases sh <;> simp only [rawModel, singleRawNModel, shape] <;> rfl,
      singleRawN_eq {count} (by decide)]
    simp only [model, shape]

private theorem decodeFields (x : Fields) :
    decode_{slug} {decode_args} =
      (do {capture}let _ ← undefined_int_at (← occLabel {site}) ()
          __ArmCertEndOfDecode (); model x : SailM Unit) := by
  change {decoder} execute_aarch64_instrs_memory_vector_single_no_wb {site} {location} {decode_args} = _
  rw [decodeShape]
  simp only [raw_eq]

theorem decode_eq : {kit}.DecodeEq encode model {decode_target} {sites} := by
{descend}
  let marked : State := {{ s with regs := Register.SEE.set {see} s.regs }}
  have h := congrFun (decodeFields x) marked
  {f"have see : form.seeIndex = {see} := rfl" if floor is not None else ""}
  simpa only [__UNKNOWN_integer, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil, occLabel_run,
    PreSail.undefined_int_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure,
    EStateM.pure, bind, EStateM.bind, marked {', opcode' if not replicate else ''}{', see' if floor is not None else ''}] using h

theorem program_run (x : Fields) (s : State) (ready : MemStep.MemReady s) :
    model x s = (program x).run s := by
  cases sh : operands x with
  | none => simp only [model, program, sh]; rfl
  | some shape =>
    simp only [model, program, sh]
    exact singleStructureN_run {count} {load_arg} shape x.rn {offset} (target x.rt) s ready

def exec : BtiStep.ExecSpec Fields where
  prog := program
  reads := vectorMemoryReads
  bti_reads := vector_bti
  prog_reads x := by
    cases sh : operands x with
    | none =>
      simp only [program, sh]
      exact .raise (by intros; rfl)
    | some shape =>
      simp only [program, sh]
      exact singleStructureN_reads {count} {load_arg} shape x.rn {offset} (target x.rt)

noncomputable def spec : FormSpec form :=
  {kit}.spec exec {sites} encode encode_mask encode_inj
    (fun w h _ => encode_onto w h) {floor_arg}(by decide) rfl

theorem step : StepTheorem spec := {step}

private theorem program_effects (x : Fields) : StructureEffectsAt {load_arg} {post_arg} (program x) := by
  cases sh : operands x with
  | none => simp only [program, sh]; exact .raise _
  | some shape =>
    simp only [program, sh]
    exact singleStructureN_effects {count} {load_arg} shape x.rn {offset} (target x.rt)

noncomputable def effects : FormEffects spec :=
  {effects_constructor} exec {sites} encode (structureWrites {load_arg} {post_arg})
    (fun x => (program_effects x).writes)
    (structureCalls {load_arg}) (fun x => (program_effects x).calls)
    (structureChoices {load_arg}) (fun x => (program_effects x).choices)
    {raises}

noncomputable def witness : FormWitness form := ⟨spec, step, effects⟩

#isaw_lint spec
#print axioms step
#print axioms witness

end {name}
"""


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=OUTPUT)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    routes = [arms(*segment, terminal=i == 8) for i, segment in enumerate(segment_paths())]
    forms = "".join(emit(*row, routes) for row in PROFILE_ROWS)
    source = HEADER + PRELUDE + decoders() + forms + "\nend IsaWitness.Std.Forms.SimdStructure\n"
    source = lean_module_source(source)
    if args.check:
        assert args.output.read_text() == source, args.output
    else:
        args.output.write_text(source)


if __name__ == "__main__":
    main()
