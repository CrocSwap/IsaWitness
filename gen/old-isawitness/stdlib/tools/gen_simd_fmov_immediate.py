#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.

"""Generate exact SIMD FMOV immediate forms, including SEE floors and overlap exclusions."""

from argparse import ArgumentParser
from pathlib import Path

from gen_reg_data import Field, HEADER, STD, encoding, inventory
from simd_route_binding import adapter, catalog_arms

from module_header import module_renderer

lean_module_source = module_renderer(
    "body", "body_reads", "byte", "case_effects", "dest", "encode_inj", "encode_mask",
    "encode_onto", "fullProgram", "halfBits", "halfLane", "halfProgram", "rangedSpec",
    "reject", "reserved", "wide", "writeImm",
)

OUTPUT = STD / "Forms/VectorLogical/FmovImmediate.lean"
RESERVED = "[(0xBFF8FC00#32, 0x0F00F400#32)]"


def exclude_reserved(fields, source, value="0x0F00F400#32"):
    source = "namespace Raw\n\n" + source
    projected = "\n".join(
        f"""abbrev Fields.{f.name} (x : Fields) : BitVec {f.width} := x.val.{f.name}
private theorem field_{f.name} (x : Fields) :
    (encode x).extractLsb' {f.low} {f.width} = x.{f.name} := Raw.field_{f.name} x.val"""
        for f in fields
    )
    return source + f"""
end Raw

abbrev form := Raw.form
def avoidsEarlier (x : Raw.Fields) : Prop := Raw.encode x &&& 0xBFF8FC00#32 ≠ {value}
abbrev Fields := {{x : Raw.Fields // avoidsEarlier x}}
def encode (x : Fields) : BitVec 32 := Raw.encode x.val
{projected}
theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := Raw.encode_mask x.val
theorem encode_inj : Function.Injective encode := fun _ _ h => Subtype.ext (Raw.encode_inj h)
theorem encode_onto (w : BitVec 32) (h : w &&& form.mask = form.value)
    (allowed : ∀ c ∈ form.reserved, w &&& c.1 ≠ c.2) : ∃ x, encode x = w := by
  obtain ⟨x, rfl⟩ := Raw.encode_onto w h
  exact ⟨⟨x, allowed (0xBFF8FC00#32, {value}) (by decide)⟩, rfl⟩
"""


def emit(half):
    name = "FmovHalfImmediate" if half else "FmovImmediate"
    form = "fmov_advsimd_aarch64_instrs_vector_" + ("fp16_movi" if half else "logical")
    floor = 339 if half else 84
    reserved = "[]" if half else RESERVED
    mask, value, see = inventory(form, floor=floor, reserved=reserved)
    byte = tuple(Field(name, offset, 1) for name, offset in zip("hgfedcba", (*range(5, 10), *range(16, 19))))
    fields = (Field("q", 30, 1),) + (() if half else (Field("op", 29, 1),)) + tuple(reversed(byte)) + (Field("rd", 0, 5),)
    args = [(0, 5, "rd"), *[(f.low, f.width, f.name) for f in byte[:5]]]
    if not half:
        args.append((12, 4, None))
    args.extend((f.low, f.width, f.name) for f in byte[5:])
    if not half:
        args.append((29, 1, "op"))
    args.append((30, 1, "q"))
    encoded = encoding(form, mask, value, fields)
    if not half:
        encoded = exclude_reserved(fields, encoded)
    excluded, reject_proof = None, ""
    if not half:
        earlier = next(g for see, g, _ in catalog_arms()[0] if see == 85)
        encoded += f"\nprivate def earlierGuard : Guard := {earlier}\n"
        excluded = "[earlierGuard]"
        reject_proof = """  have rejected : Rejects (encode x) [earlierGuard] := by
    intro guard present
    simp only [List.mem_singleton] at present
    subst guard
    apply Bool.eq_false_iff.mpr
    intro matchWord
    simp only [earlierGuard, Guard.test, Bool.and_eq_true, beq_iff_eq] at matchWord
    have opZero : x.val.op = 0#1 := by
      have top := congrArg (fun w : BitVec 11 => w.getLsbD 10) matchWord.2.1
      simp only [BitVec.getLsbD_extractLsb'] at top
      have opBit := congrArg (fun w : BitVec 1 => w.getLsbD 0) (field_op x)
      simp only [BitVec.getLsbD_extractLsb'] at opBit
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have zero : i = 0 := by omega
      subst i
      change (true && (encode x).getLsbD 29) = false at top
      change (true && (encode x).getLsbD 29) = x.val.op.getLsbD 0 at opBit
      exact opBit.symm.trans top
    apply x.property
    change encode x &&& 0xBFF8FC00#32 = 0x0F00F400#32
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [encode, Raw.encode, opZero, BitVec.getLsbD_and, BitVec.getLsbD_append]
    iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
"""
    onto = "(fun w h _ => encode_onto w h)" if half else "encode_onto"
    selected = "halfProgram bti (wide x) (dest x) (byte x)" if half else "fullProgram bti x.op x.q (dest x) (byte x)"
    effects = "half_effects bti (wide x) (dest x) (byte x)" if half else "full_effects bti x.op x.q (dest x) (byte x)"
    dependencies = "half_reads bti (wide x) (dest x) (byte x)" if half else "full_reads bti x.op x.q (dest x) (byte x)"
    decoder = f"decode_{form}"
    arguments = " ".join(f"x.{field}" if field else "15#4" for _, _, field in args)
    if half:
        execution = f"""  change {decoder} {arguments} {{ s with regs := Register.SEE.set {see} s.regs }} =
    (halfProgram bti (wide x) (dest x) (byte x)).run {{ s with regs := Register.SEE.set {see} s.regs }}
  exact half_decode bti x.rd x.h x.g x.f x.e x.d x.c x.b x.a x.q _ hb (ReadyBtiStep.preparedConfig ready {see} [])"""
    else:
        execution = f"""  change {decoder} {arguments} {{ s with regs := Register.SEE.set {see} s.regs }} =
    (fullProgram bti x.op x.q (dest x) (byte x)).run {{ s with regs := Register.SEE.set {see} s.regs }}
  rw [full_shape]
  exact full_run bti x.op x.q (dest x) (byte x) _ hb (ReadyBtiStep.preparedConfig ready {see} [])"""
    return f"""namespace {name}

{encoded}
{adapter(form, args, 6, floor=floor, reserved=reserved, fields=fields, excluded=excluded, reject_proof=reject_proof)}
private def dest (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
private def wide (x : Fields) : Bool := x.q == 1#1
private def byte (x : Fields) : BitVec 8 := x.a +++ x.b +++ x.c +++ x.d +++ x.e +++ x.f +++ x.g +++ x.h

private def body (_ : Type) [SailReal real] (bti : Bool) (x : Fields) : Prog := {selected}

private theorem body_reads (real : Type) [SailReal real] (bti : Bool) (x : Fields) :
    (body real bti x).Reads ScalarFP.reads := {dependencies}

private theorem decode_eq : Sign.RealEndOfDecode.DecodeEq form encode body := by
  intro bti real _ x pc s ready hb
  have skip : (Register.SEE.get s.regs <b {floor}) = false :=
    decide_eq_false (Int.not_lt.mpr (ready.seeGe {floor} rfl))
  rw [(binding x).dispatch real pc s skip (BtiStep.ready_see form s ready)]
{execution}

noncomputable def spec : FormSpec form :=
  rangedSpec body body_reads encode encode_mask encode_inj {onto} {floor} (by decide) rfl

theorem step : StepTheorem spec := rangedStep decode_eq

private theorem body_effects (real : Type) [SailReal real] (bti : Bool) (x : Fields) :
    ScalarFP.EffectsOf (body real bti x) := {effects}

private theorem case_effects (c : Case Fields) (hc : c ∈ spec.cases)
    (real : Type) [SailReal real] (x : Fields) : ScalarFP.EffectsOf (c.prog real x) :=
  Sign.RealEndOfDecode.cases_effects body form.seeIndex body_effects c hc real x

noncomputable def effects : FormEffects spec where
  writes := ScalarFP.writes
  writes_ok c hc real _ x := (case_effects c hc real x).writes
  calls := ScalarFP.calls
  calls_ok c hc real _ x := (case_effects c hc real x).calls
  choices := ScalarFP.choices
  choices_ok c hc real _ x := (case_effects c hc real x).choices
  raises := true
  raises_ok impossible := Bool.noConfusion impossible

noncomputable def witness : FormWitness form where
  spec := spec
  step := step
  effects := effects

#isaw_lint spec
#print axioms step
#print axioms witness

end {name}
""".replace("private def body (_ : Type)", "private noncomputable def body (real : Type)")


def generate():
    return HEADER + r"""
import IsaWitness.Std.Forms.VectorLogical.ImmediateProgram
import IsaWitness.Std.Forms.ScalarFP.SignValue
import IsaWitness.Std.Kit.SimdEffectFacts
import IsaWitness.Std.Kit.Regime
import IsaWitness.Std.Kit.RangedBtiStep

/-! Exact SIMD FMOV immediate forms. Generated by tools/gen_simd_fmov_immediate.py. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.SimdSegments
open IsaWitness.Std.SimdAccess IsaWitness.Std.SimdReg
open IsaWitness.Std.Forms.VectorLogical IsaWitness.Std.Forms.ScalarFP
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.Std.Forms.VectorLogical

private def halfLane (imm8 : BitVec 8) : BitVec 16 :=
  let sign := BitVec.setWidth 1 (BitVec.join1 [BitVec.access imm8 7])
  let exponent := BitVec.setWidth 1 (BitVec.join1 [BitVec.access imm8 6])
  (((sign +++ ~~~exponent) +++ BitVec.replicateBits exponent 2) +++ Sail.BitVec.extractLsb imm8 5 0) +++ 0#6

private def halfBits (wide : Bool) (imm8 : BitVec 8) : BitVec (dataSize wide) :=
  Sail.BitVec.castWidth (BitVec.replicateBits (halfLane imm8) (dataSize wide / 16))

private noncomputable def writeImm (wide : Bool) (d : Fin 32) (bits : BitVec (dataSize wide)) : Prog :=
  checkAdvSimd (SimdReg.writeV d (fun _ => bits))

private theorem writeImm_run (wide : Bool) (d : Fin 32) (bits : BitVec (dataSize wide)) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    execute_aarch64_instrs_vector_fp16_movi (dataSize wide) bits d.val s = (writeImm wide d bits).run s := by
  rw [writeImm, ← checkAdvSimd_run _ s cfg.el0 cfg.noAArch32Above cfg.aa64el0]
  unfold execute_aarch64_instrs_vector_fp16_movi CheckFPAdvSIMDEnabled64
  cases h : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [Bind.bind, EStateM.bind, h]
  | ok v t =>
    have same := checkAdvSimd_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 h
    have ready : ReadyBtiStep.ExecutionConfig t.regs := by rwa [same]
    simp only [Bind.bind, EStateM.bind, h, Sail.BitVec.castWidth_eq]
    exact SimdReg.writeV_run d (dataSize_legal wide) (fun _ => bits) t ready

private theorem writeImm_reads (wide : Bool) (d : Fin 32) (bits : BitVec (dataSize wide)) :
    (writeImm wide d bits).Reads ScalarFP.reads := by
  unfold writeImm
  apply checkAdvSimd_reads ScalarFP.reads_access
  exact SimdReg.writeV_reads _ _ ScalarFP.reads_access
    (fun _ h => by simp [ScalarFP.reads, VectorResult.reads, h])
    (fun _ h => by simp [ScalarFP.reads, VectorResult.reads, h])
    (ScalarFP.reads_vector d) (fun _ _ _ => rfl)

private theorem writeImm_effects (wide : Bool) (d : Fin 32) (bits : BitVec (dataSize wide)) :
    ScalarFP.EffectsOf (writeImm wide d bits) := by
  have writes : ScalarFP.EffectsOf (SimdReg.writeV d (fun _ => bits)) :=
    SimdReg.writeV_effects d _ (by simp [ScalarFP.writes]) (by decide : 514 ∈ ScalarFP.choices)
  exact ⟨SimdEffectFacts.writes_checkAdvSimd writes.writes,
    SimdEffectFacts.calls_checkAdvSimd (by decide) (by decide) writes.calls,
    SimdEffectFacts.choices_checkAdvSimd (by decide) (by decide) (by decide) writes.choices⟩

private def reject (bti : Bool) : Prog := EodCases.eodW bti (.raise (fun _ => .Error_Undefined ()))

private theorem reject_run (bti : Bool) (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (reject bti).run s = (do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ()) : SailM Unit) s :=
  (EodCases.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0 rfl).symm

private theorem accept_run (bti wide : Bool) (d : Fin 32) (bits : BitVec (dataSize wide)) (s : State)
    (hb : featureAt s.regs .FEAT_BTI = bti) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (EodCases.eodW bti (writeImm wide d bits)).run s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => execute_aarch64_instrs_vector_fp16_movi (dataSize wide) bits d.val) s :=
  (EodCases.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0 (writeImm_run wide d bits s cfg)).symm

private noncomputable def halfProgram (bti wide : Bool) (d : Fin 32) (imm : BitVec 8) : Prog :=
  testRegs (fun r => featureAt r .FEAT_FP16)
    (EodCases.eodW bti (writeImm wide d (halfBits wide imm))) (reject bti)

private theorem half_reads (bti wide : Bool) (d : Fin 32) (imm : BitVec 8) :
    (halfProgram bti wide d imm).Reads ScalarFP.reads :=
  testRegs_reads (fun _ _ h => FeatureGate.feature_agree .FEAT_FP16 h (ScalarFP.reads_access _ (by decide)))
    (EodCases.eodW_reads ScalarFP.reads_bti bti (writeImm_reads _ _ _))
    (EodCases.eodW_reads ScalarFP.reads_bti bti (.raise (fun _ _ _ => rfl)))

private theorem half_effects (bti wide : Bool) (d : Fin 32) (imm : BitVec 8) :
    ScalarFP.EffectsOf (halfProgram bti wide d imm) :=
  .test (Sign.eod_effects bti (writeImm_effects _ _ _)) (Sign.eod_effects bti (.raise _))

private theorem half_decode (bti : Bool) (d : BitVec 5) (h g f e dBit c b a q : BitVec 1) (s : State)
    (hb : featureAt s.regs .FEAT_BTI = bti) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    decode_fmov_advsimd_aarch64_instrs_vector_fp16_movi d h g f e dBit c b a q s =
      (halfProgram bti (q == 1#1) ⟨d.toNat, d.isLt⟩ (a +++ b +++ c +++ dBit +++ e +++ f +++ g +++ h)).run s := by
  unfold halfProgram
  cases hp : featureAt s.regs .FEAT_FP16 <;>
    simp only [testRegs, Prog.run_test, hp, Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  all_goals
    first | rw [accept_run _ _ _ _ _ hb cfg] | rw [reject_run _ _ hb cfg]
    unfold decode_fmov_advsimd_aarch64_instrs_vector_fp16_movi
    simp only [HaveFP16Ext, feature_run, hp, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      Bool.true_eq, ↓reduceIte, Bind.bind, EStateM.bind, pure, EStateM.pure]
  all_goals
    first | rfl | rcases IsaWitness.Std.Regime.bit1_cases q with rfl | rfl <;> rfl

private def reserved (op q : BitVec 1) : Bool := (op == 1#1) && (q == 0#1)

private noncomputable def fullProgram (bti : Bool) (op q : BitVec 1) (d : Fin 32) (imm : BitVec 8) : Prog :=
  .bump 4285 <|
    if reserved op q then reject bti
    else BtiStep.bumps expansionSites (EodCases.eodW bti
      (writeImm (q == 1#1) d (Imm.repeatImm (q == 1#1) (expanded op 15#4 imm))))

private theorem full_reads (bti : Bool) (op q : BitVec 1) (d : Fin 32) (imm : BitVec 8) :
    (fullProgram bti op q d imm).Reads ScalarFP.reads := by
  unfold fullProgram
  apply Prog.Reads.bump
  split
  · exact EodCases.eodW_reads ScalarFP.reads_bti bti (.raise (fun _ _ _ => rfl))
  · exact BtiStep.bumps_reads _ _ (EodCases.eodW_reads ScalarFP.reads_bti bti (writeImm_reads _ _ _))

private theorem full_effects (bti : Bool) (op q : BitVec 1) (d : Fin 32) (imm : BitVec 8) :
    ScalarFP.EffectsOf (fullProgram bti op q d imm) := by
  unfold fullProgram
  apply ProgramEffects.bump
  split
  · exact Sign.eod_effects bti (.raise _)
  · exact .bumps _ (Sign.eod_effects bti (writeImm_effects _ _ _))

private noncomputable def fullModel (op q : BitVec 1) (d : Fin 32) (imm8 : BitVec 8) : SailM Unit := do
  let _ ← occLabel 4285
  if reserved op q then
    __ArmCertEndOfDecode ()
    sailThrow (.Error_Undefined ())
  else
    let imm64 ← AdvSIMDExpandImm op 15#4 imm8
    __ArmCertEndOfDecode ()
    execute_aarch64_instrs_vector_fp16_movi (dataSize (q == 1#1)) (Imm.repeatImm (q == 1#1) imm64) d.val

private theorem full_shape (d : BitVec 5) (h g f e dBit c b a op q : BitVec 1) (s : State) :
    decode_fmov_advsimd_aarch64_instrs_vector_logical d h g f e dBit 15#4 c b a op q s =
      fullModel op q ⟨d.toNat, d.isLt⟩ (a +++ b +++ c +++ dBit +++ e +++ f +++ g +++ h) s := by
  rcases IsaWitness.Std.Regime.bit1_cases op with rfl | rfl <;> rcases IsaWitness.Std.Regime.bit1_cases q with rfl | rfl
  all_goals
    unfold decode_fmov_advsimd_aarch64_instrs_vector_logical fullModel
    simp (config := {decide := true}) only [reserved, Imm.repeatImm, dataSize, bind, EStateM.bind, pure,
      EStateM.pure, occLabel_run, undefined_ImmediateOp, PreSail.internal_pick_at, PreSail.chooseAt,
      get, getThe, MonadStateOf.get, EStateM.get, Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  all_goals first | rfl | cases __ArmCertEndOfDecode () (bumpState 4285 s) <;> rfl

private theorem full_run (bti : Bool) (op q : BitVec 1) (d : Fin 32) (imm : BitVec 8) (s : State)
    (hb : featureAt s.regs .FEAT_BTI = bti) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    fullModel op q d imm s = (fullProgram bti op q d imm).run s := by
  let t := bumpState 4285 s
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := cfg
  have hbT : featureAt t.regs .FEAT_BTI = bti := hb
  unfold fullModel fullProgram
  simp only [Prog.run_bump, Bind.bind, EStateM.bind, occLabel_run]
  split
  · rename_i bad
    simpa only [bad, ↓reduceIte, Bind.bind, EStateM.bind] using (reject_run bti t hbT cfgT).symm
  · rename_i good
    let u := BtiStep.bumpsState expansionSites t
    have regs : u.regs = s.regs := BtiStep.bumpsState_regs _ _
    have cfgU : ReadyBtiStep.ExecutionConfig u.regs := by rwa [regs]
    have hbU : featureAt u.regs .FEAT_BTI = bti := by rwa [regs]
    have expansion := expand_run op 15#4 imm (bumpState 4285 s) cfgT.aarch64 cfgT.aa64el0
    simp only [good, ite_false, BtiStep.run_bumps, expansion, Bind.bind, EStateM.bind]
    exact (accept_run bti (q == 1#1) d _ u hbU cfgU).symm

private noncomputable def rangedSpec {F : Type} {form : Form} (D : Sign.RealEndOfDecode.Program F)
    (reads : ∀ (real : Type) [SailReal real] (b : Bool) (x : F), (D real b x).Reads ScalarFP.reads)
    (encode : F → BitVec 32) (em : ∀ x, encode x &&& form.mask = form.value)
    (inj : Function.Injective encode)
    (onto : ∀ w, w &&& form.mask = form.value → (∀ c ∈ form.reserved, w &&& c.1 ≠ c.2) → ∃ x, encode x = w)
    (floor : Int) (lower : floor < form.seeIndex) (floorEq : form.seeFloor = some floor) : FormSpec form where
  Fields := F
  encode := encode
  encode_mask := em
  encode_inj := inj
  encode_onto := onto
  cases := Sign.RealEndOfDecode.cases D form.seeIndex
  sat := by
    have each (bti : Bool) : ∃ s : State, UserReady form s ∧
        (Sign.RealEndOfDecode.caseB D form.seeIndex bti).ctx.Holds s.regs :=
      ⟨RangedBtiStep.floorState floor bti, RangedBtiStep.floorState_ready form floor lower floorEq bti,
        fun a h => by
          simp only [Sign.RealEndOfDecode.caseB, List.mem_singleton] at h
          subst a
          rw [Atom.holds, RangedBtiStep.floorState_bti]
          exact beq_self_eq_true bti⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact each false
    · obtain rfl := List.mem_singleton.mp hc
      exact each true
  covers s _ := by
    refine ⟨Sign.RealEndOfDecode.caseB D form.seeIndex (featureAt s.regs .FEAT_BTI), ?_, ?_⟩
    · cases featureAt s.regs .FEAT_BTI <;> simp [Sign.RealEndOfDecode.cases]
    · intro a h
      simp only [Sign.RealEndOfDecode.caseB, List.mem_singleton] at h
      subst a
      simp [Atom.holds]
  reads := ScalarFP.reads
  reads_ok := by
    have each (bti : Bool) (real : Type) [SailReal real] (x : F) :
        ((Sign.RealEndOfDecode.caseB D form.seeIndex bti).prog real x).Reads ScalarFP.reads :=
      BtiStep.prefix_reads _ _ _ (reads real bti x)
    intro c hc real _ x
    rcases List.mem_cons.mp hc with rfl | hc
    · exact each false real x
    · obtain rfl := List.mem_singleton.mp hc
      exact each true real x

private theorem rangedStep {F : Type} {form : Form} {D : Sign.RealEndOfDecode.Program F}
    {reads encode em inj onto floor lower floorEq}
    (eq : Sign.RealEndOfDecode.DecodeEq form encode D) :
    StepTheorem (rangedSpec (form := form) D reads encode em inj onto floor lower floorEq) := by
  intro c hc real _ x pc s ready hctx
  rcases List.mem_cons.mp hc with rfl | hc
  · exact eq false real x pc s ready (by simpa [Atom.holds] using hctx _ (List.Mem.head _))
  · obtain rfl := List.mem_singleton.mp hc
    exact eq true real x pc s ready (by simpa [Atom.holds] using hctx _ (List.Mem.head _))
""" + emit(True) + emit(False) + "\nend IsaWitness.Std.Forms.VectorLogical\n"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=OUTPUT)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    source = generate()
    source = lean_module_source(source)
    if args.check:
        assert args.output.read_text() == source, args.output
    else:
        args.output.write_text(source)


if __name__ == "__main__":
    main()
