#!/usr/bin/env python3
"""Table-driven generator for all 21 SimdFp* Load/Store Forms.Open.step proofs (D934/D937/D969).

Emits 3 modules under IsaWitness/ModelIface/Decode/FormsStep/:
  - SimdFpSingleForms.lean     (7 forms: Literal 1, Ordered 2, Register 2, Unsigned 2)
  - SimdFpImmediateForms.lean  (6 forms: LdrPost, LdrPre, Ldur, StrPost, StrPre, Stur)
  - SimdFpPairForms.lean       (8 forms: Ldnp, LdpOffset, LdpPost, LdpPre, Stnp, StpOffset, StpPost, StpPre)
"""
import os, sys

COMMON_IMPORTS = """\
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.ModelIface.Core.Interface.Model.Add2
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.BigEndian
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.RangeTransfer
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDFP
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Sequence
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.WbDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Writeback
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescASIMD
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.RangeFold
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdVectorStore
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.UserView.ReadOk
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorResult
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Decode.LdstRouting
public import IsaWitness.ModelIface.Decode.LdstSegments
public import IsaWitness.ModelIface.Decode.FormsStep.SimdFpBaseKernel
public import IsaWitness.ModelIface.Decode.FormsStep.SimdFpImmRegKernel
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithDotKernel"""

COMMON_VARS = """\
variable
  [hGPR : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
  [hSP0 : IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts]
  [hSP1 : IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Add1.Facts]
  [hEC : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
  [hAl : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
  [hBE : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
  [hRT : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.RangeTransfer.Facts]
  [hSF1 : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDFP.Add1.Facts]
  [hSPF : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames.Facts]
  [hSeq : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Sequence.Facts]
  [hSg : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Single.Facts]
  [hWbD : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts]
  [hWb : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Writeback.Facts]
  [hAD0 : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Facts]
  [hAD1 : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Add1.Facts]
  [hAEL0 : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescEL0.Facts]
  [hMS : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts]
  [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
  [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
  [hSVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
  [hRO0 : IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part0]
  [hRO1 : IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part1]
  [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
  [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
  [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
  [hBTI : IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
  [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [hReg : IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [hRun0 : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
  [hRun1 : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]
  [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]"""

MEM_BTI_STEP = """\
private theorem memBtiStep {f : Form} {α : Type} {exec : BtiStep.ExecSpec α}
    {enc : α → BitVec 32} {m : α → ArmFull.SailM Unit} {see : Int}
    (hsee : see = f.seeIndex)
    (hdec : ∀ (real : Type) [Sail.SailReal real] (x : α) (pc : BitVec 64) (s : State),
      (Model.Register.SEE.get s.regs == -1) = true →
      Model.execute real pc (enc x) s =
        (do ArmFull.Functions.__ArmCertEndOfDecode (); m x : ArmFull.SailM Unit)
          { s with regs := Model.Register.SEE.set see s.regs })
    (hrun : ∀ (x : α) (s : State), MemReady s → m x s = (exec.prog x).run s) :
    ∀ c ∈ BtiStep.cases exec f.seeIndex [], ∀ (real : Type) [Sail.SailReal real] (x : α)
      (pc : BitVec 64) (s : State), UserReady f s → c.sat s.regs →
      Model.execute real pc (enc x) s = (c.prog real x).run s := by
  intro c hc real _ x pc s ready hsat
  simp only [BtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · rw [hdec real x pc s (hBTI.ready_see f s ready)]
    have hmr := hMS.memReady_decode f.seeIndex [] (hMS.memReady_of ready)
    have hfb : featureAt { s with regs := Model.Register.SEE.set f.seeIndex s.regs } .FEAT_BTI =
        true := hsat
    have hfb' : featureAt ({ s with regs := Model.Register.SEE.set f.seeIndex s.regs }).regs
        .FEAT_BTI = true := hsat
    rw [hsee]
    exact hEC.eod_bti true f.seeIndex [] (m x) (exec.prog x) s ready hsat
      (fun u hu => hrun x u (sameMemReady hmr hu))
  · rw [hdec real x pc s (hBTI.ready_see f s ready)]
    have hmr := hMS.memReady_decode f.seeIndex [] (hMS.memReady_of ready)
    rw [hsee]
    exact hEC.eod_bti false f.seeIndex [] (m x) (exec.prog x) s ready hsat
      (fun u hu => hrun x u (sameMemReady hmr hu))"""

FIELD_LEMMA = """\
private theorem field_{name} (x : F) :
    (enc x).extractLsb' {lo} {w} = {rhs} := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [enc, {enc_full}, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate {w} (rcases i with _ | i; · simp (config := {{decide := true}}))
  omega"""

MASK_LEMMA = """\
private theorem encode_mask (x : F) : enc x &&& {mask} = {val} := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [enc, {enc_full}, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {{decide := true}}))
  omega"""

BINDING_TMPL = """\
private theorem binding (x : F) (real : Type) [Sail.SailReal real] (pc : Int)
    (s : State) (ready : (Model.Register.SEE.get s.regs <b {see}) = true) :
    (ArmFull.Functions.__DecodeA64 (real := real) pc (enc x) : ArmFull.SailM Unit) s =
      Model.{dec}
        {dec_args}
        {{ s with regs := Model.Register.SEE.set {see} s.regs }} := by
  have pinned : enc x &&& {mask} = {val} := encode_mask x
  let segments := LdstSegments.blocks pc (enc x)
  have segmentIndex : {seg} < segments.length := by change {seg} < 9; decide
  let arm := List.get segments[{seg}] ⟨{arm}, by change {arm} < {arm_len}; decide⟩
  have winner : segments[{seg}].find? (fun entry => entry.route.see == {see}) = some arm := rfl
  have certificate :
      certifiedSegment LdstSegments.catalog {seg} {mask} {val} none {see} = true := by
    decide +kernel
  have lower : FromFloor none (Model.Register.SEE.get s.regs) := by
    intro _ h; cases h
  have exactCall := LdstSegments.decodeCertified (real := real) pc s {seg} segmentIndex none {see}
    arm pinned (LdstRouting.restrictTop pinned (by decide) (by decide)) lower
    (of_decide_eq_true ready) certificate winner
  rw [exactCall]
  change Model.{dec}
    {slice_args}
    {{ s with regs := Model.Register.SEE.set {see} s.regs }} = _
  simp only [Sail.BitVec.slice, {field_lemmas}]"""


def fmt_slice_args(slices):
    parts = [f"(Sail.BitVec.slice (enc x) {lo} {w})" for (lo, w) in slices]
    lines = []
    cur = ""
    for p in parts:
        if not cur:
            cur = p
        elif len(cur) + 1 + len(p) <= 92:
            cur += " " + p
        else:
            lines.append(cur)
            cur = p
    if cur:
        lines.append(cur)
    return "\n    ".join(lines)


def wrap_line(line):
    if len(line) <= 100 or line.lstrip().startswith("--") or '"' in line:
        return [line]
    indent = len(line) - len(line.lstrip(" "))
    res = []
    cur = line
    cont_indent = " " * (indent + 4)
    min_pos = indent + 1
    while len(cur) > 100:
        idx = cur.rfind(" ", min_pos, 99)
        if idx < min_pos:
            break
        res.append(cur[:idx])
        cur = cont_indent + cur[idx + 1:]
        min_pos = len(cont_indent) + 1
    res.append(cur)
    return res


def wrap_text(text):
    out = []
    for line in text.splitlines():
        out.extend(wrap_line(line))
    return "\n".join(out) + "\n"


def emit_single_forms():
    out = [f"""\
/- SPDX-License-Identifier: Apache-2.0 -/
module
{COMMON_IMPORTS}
public import IsaWitness.Forms.SimdFpLiteral.Data
public import IsaWitness.Forms.SimdFpLiteral.Table0
public import IsaWitness.Forms.SimdFpOrdered.Data
public import IsaWitness.Forms.SimdFpOrdered.Table0
public import IsaWitness.Forms.SimdFpRegister.Data
public import IsaWitness.Forms.SimdFpRegister.Table0
public import IsaWitness.Forms.SimdFpUnsigned.Data
public import IsaWitness.Forms.SimdFpUnsigned.Table0

/-!
# `IsaWitness.ModelIface.Decode.FormsStep.SimdFpSingleForms` (D934 / D937 / D969)

Generated by `tools/forms/ct1gen/gen_simdfp_forms.py`.
Ports `FormData.Step` for 7 SIMD/FP single-register Load/Store forms:
- `SimdFpLiteral` (1): `LdrLit`
- `SimdFpOrdered` (2): `Ldapur`, `Stlur`
- `SimdFpRegister` (2): `Ldr`, `Str`
- `SimdFpUnsigned` (2): `Ldr`, `Str`
-/

@[expose] public noncomputable section
open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Std.MemStep
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.FormsStep.SimdFpBaseKernel
open IsaWitness.ModelIface.Decode.FormsStep.SimdFpImmRegKernel
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithDotKernel (bit1_cases bit2_cases)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.SimdFpSingleForms

{COMMON_VARS}

private theorem toIndex (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp

private theorem tagRN (r : BitVec 5) : ((r.toNat : Int) != 31) = (r.toNat != 31) := by
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne]
  omega

private theorem memBtiStep {{f : Form}} {{α : Type}}
    {{exec : IsaWitness.Forms.Impl.BtiStep.ExecSpec α}}
    {{enc : α → BitVec 32}} {{m : α → ArmFull.SailM Unit}} {{see : Int}}
    (hsee : see = f.seeIndex)
    (hdec : ∀ (real : Type) [Sail.SailReal real] (x : α) (pc : Int) (s : State),
      (Model.Register.SEE.get s.regs <b see) = true →
      (ArmFull.Functions.__DecodeA64 (real := real) pc (enc x) : ArmFull.SailM Unit) s =
        (do ArmFull.Functions.__ArmCertEndOfDecode (); m x : ArmFull.SailM Unit)
          {{ s with regs := Model.Register.SEE.set see s.regs }})
    (hrun : ∀ (x : α) (s : State), MemReady s → m x s = (exec.prog x).run s) :
    ∀ c ∈ IsaWitness.Forms.Impl.BtiStep.cases exec f.seeIndex [],
      ∀ (real : Type) [Sail.SailReal real] (x : α) (pc : Int) (s : State),
      UserReady f s → c.ctx.Holds s.regs →
      (ArmFull.Functions.__DecodeA64 (real := real) pc (enc x) : ArmFull.SailM Unit) s =
        (c.prog real x).run s := by
  intro c hc real _ x pc s ready hsat
  simp only [IsaWitness.Forms.Impl.BtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  have hmr := hMS.memReady_decode f.seeIndex [] (hMS.memReady_of ready)
  have hmr' : MemReady {{ s with regs := Model.Register.SEE.set f.seeIndex s.regs }} := by
    simpa [BtiStep.bumpsState] using hmr
  rcases hc with rfl | rfl
  · have hb : featureAt ({{ s with regs := Model.Register.SEE.set f.seeIndex s.regs }}).regs
        .FEAT_BTI = false := by
      have h0 := hsat (.feature .FEAT_BTI false) (by simp [IsaWitness.Forms.Impl.BtiStep.caseOff])
      simpa [Atom.holds, beq_iff_eq, featureAt] using h0
    rw [hdec real x pc s (hsee ▸ hBTI.ready_see f s ready), hsee]
    change EStateM.bind (ArmFull.Functions.__ArmCertEndOfDecode ()) (fun _ => m x) _ =
      (BtiStep.decodePrefix f.seeIndex [] (EodCases.eodW false (exec.prog x))).run s
    rw [BtiStep.decodePrefix, hRun1.run_setRegs]
    exact hEC.eod_bind false (m x) (exec.prog x) _ hb hmr'.nRW hmr'.aa64el0 (hrun x _ hmr')
  · have hb : featureAt ({{ s with regs := Model.Register.SEE.set f.seeIndex s.regs }}).regs
        .FEAT_BTI = true := by
      have h0 := hsat (.feature .FEAT_BTI true) (by simp [IsaWitness.Forms.Impl.BtiStep.caseOn])
      simpa [Atom.holds, beq_iff_eq, featureAt] using h0
    rw [hdec real x pc s (hsee ▸ hBTI.ready_see f s ready), hsee]
    change EStateM.bind (ArmFull.Functions.__ArmCertEndOfDecode ()) (fun _ => m x) _ =
      (BtiStep.decodePrefix f.seeIndex [] (EodCases.eodW true (exec.prog x))).run s
    rw [BtiStep.decodePrefix, hRun1.run_setRegs]
    exact hEC.eod_bind true (m x) (exec.prog x) _ hb hmr'.nRW hmr'.aa64el0 (hrun x _ hmr')
"""]

    # 1. SimdFpLiteral
    ft = "IsaWitness.Forms.Impl.Forms.SimdFpLiteral.Fields"
    enc = "IsaWitness.Forms.Impl.Forms.SimdFpLiteral.encode"
    out.append(f"""\
/-! ### 1. `SimdFpLiteral` (1 form) -/
namespace Literal

private abbrev F := {ft}
private abbrev enc := {enc}

{FIELD_LEMMA.format(name="opc", enc_full=enc, lo=30, w=2, rhs="x.opc")}

{FIELD_LEMMA.format(name="imm", enc_full=enc, lo=5, w=19, rhs="x.imm")}

{FIELD_LEMMA.format(name="rt", enc_full=enc, lo=0, w=5, rhs="x.rt")}

{MASK_LEMMA.format(enc_full=enc, mask="0x3F000000#32", val="0x1C000000#32")}

{BINDING_TMPL.format(
    dec="decode_ldr_lit_fpsimd_aarch64_instrs_memory_literal_simdfp",
    dec_args="x.rt x.imm x.opc", see=627, mask="0x3F000000#32", val="0x1C000000#32",
    seg=5, arm=25, arm_len=46,
    slice_args=fmt_slice_args([(0, 5), (5, 19), (30, 2)]),
    field_lemmas="field_rt, field_imm, field_opc"
)}

private def model (x : F) : ArmFull.SailM Unit :=
  match IsaWitness.Forms.Impl.Forms.SimdFpLiteral.transferSize x.opc with
  | none => Sail.ConcurrencyInterfaceV1.PreSail.sailThrow (.Error_Undefined ())
  | some w =>
      ArmFull.Functions.execute_aarch64_instrs_memory_literal_simdfp false
        (IsaWitness.Forms.Impl.Forms.SimdFpLiteral.offset x.imm) w.transfer.bytes
        (IsaWitness.Forms.Impl.Forms.SimdFpLiteral.target x.rt).val false

private theorem decodeFields (rt : BitVec 5) (imm : BitVec 19) (opc : BitVec 2) :
    Model.decode_ldr_lit_fpsimd_aarch64_instrs_memory_literal_simdfp rt imm opc =
      (do ArmFull.Functions.__ArmCertEndOfDecode (); model ⟨opc, imm, rt⟩ : ArmFull.SailM Unit) := by
  rcases bit2_cases opc with rfl | rfl | rfl | rfl <;>
    simp (config := {{decide := true}}) only [
      Model.decode_ldr_lit_fpsimd_aarch64_instrs_memory_literal_simdfp, model,
      IsaWitness.Forms.Impl.Forms.SimdFpLiteral.transferSize,
      IsaWitness.Forms.Impl.Forms.SimdFpLiteral.offset,
      IsaWitness.Forms.Impl.Forms.SimdFpLiteral.target,
      IsaWitness.Forms.Impl.LdstKit.VectorPairSize.transfer,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.bytes,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.scale, toIndex,
      Nat.reducePow, Nat.reduceMul, ArmFull.assert, Sail.ConcurrencyInterfaceV1.PreSail.assert,
      pure_bind, bind_assoc, Bool.false_eq_true, Bool.true_eq, ↓reduceIte] <;> rfl

theorem step : FormData.Step IsaWitness.Forms.Impl.Forms.SimdFpLiteral.data := by
  unfold FormData.Step
  simp only [IsaWitness.Forms.Impl.Forms.SimdFpLiteral.data, Bool.false_eq_true, ↓reduceIte]
  refine memBtiStep (m := model) rfl ?_ ?_
  · intro real _ x pc s ready
    rw [binding x real pc s ready]
    exact congrFun (decodeFields x.rt x.imm x.opc) _
  · intro x s ready
    dsimp only [IsaWitness.Forms.Impl.Forms.SimdFpLiteral.exec]
    unfold model IsaWitness.Forms.Impl.Forms.SimdFpLiteral.program
    cases IsaWitness.Forms.Impl.Forms.SimdFpLiteral.transferSize x.opc
    · rw [hRun1.run_raise]; rfl
    · exact vectorLiteral_run _ _ _ s ready

end Literal
""")

    # 2. SimdFpOrdered (Ldapur, Stlur)
    out.append("""\
/-! ### 2. `SimdFpOrdered` (2 forms: `Ldapur`, `Stlur`) -/
namespace Ordered

private def orderedModel (load : Bool) (rn rt : BitVec 5) (imm : BitVec 9)
    (size : Option VTS) : ArmFull.SailM Unit :=
  match size with
  | none => Sail.ConcurrencyInterfaceV1.PreSail.sailThrow (.Error_Undefined ())
  | some w =>
      ArmFull.Functions.execute_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered
        w.bits (IsaWitness.Forms.Impl.LdstKit.structureOp load) rn.toNat
        (sign_extend imm 64) false
        (IsaWitness.Forms.Impl.Forms.SimdFpOrdered.target rt).val (rn.toNat != 31) false
""")

    ordered_specs = [
        ("Ldapur", "true", "1#1", ".MemOp_LOAD", 564, "0x3F600C00#32", "0x1D400800#32", 3, 16, 28,
         "decode_ldapur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered"),
        ("Stlur", "false", "0#1", ".MemOp_STORE", 565, "0x3F600C00#32", "0x1D000800#32", 3, 17, 28,
         "decode_stlur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered"),
    ]
    for name, load, lowbit, memop, see, mask, val, seg, arm, arm_len, dec in ordered_specs:
        ft = f"IsaWitness.Forms.Impl.Forms.SimdFpOrdered.{name}.Fields"
        enc = f"IsaWitness.Forms.Impl.Forms.SimdFpOrdered.{name}.encode"
        out.append(f"""\
namespace {name}

private abbrev F := {ft}
private abbrev enc := {enc}

{FIELD_LEMMA.format(name="size", enc_full=enc, lo=30, w=2, rhs="x.size")}

{FIELD_LEMMA.format(name="opc", enc_full=enc, lo=22, w=2, rhs=f"(x.high +++ {lowbit})")}

{FIELD_LEMMA.format(name="imm", enc_full=enc, lo=12, w=9, rhs="x.imm")}

{FIELD_LEMMA.format(name="rn", enc_full=enc, lo=5, w=5, rhs="x.rn")}

{FIELD_LEMMA.format(name="rt", enc_full=enc, lo=0, w=5, rhs="x.rt")}

{MASK_LEMMA.format(enc_full=enc, mask=mask, val=val)}

{BINDING_TMPL.format(
    dec=dec,
    dec_args=f"x.rt x.rn x.imm (x.high +++ {lowbit}) x.size",
    see=see, mask=mask, val=val, seg=seg, arm=arm, arm_len=arm_len,
    slice_args=fmt_slice_args([(0, 5), (5, 5), (12, 9), (22, 2), (30, 2)]),
    field_lemmas="field_rt, field_rn, field_imm, field_opc, field_size"
)}

private def model (x : F) : ArmFull.SailM Unit :=
  orderedModel {load} x.rn x.rt x.imm
    (IsaWitness.Forms.Impl.Forms.SimdFpUnsigned.transferSize x.high x.size)

private theorem decodeFields (rt rn : BitVec 5) (imm : BitVec 9) (high : BitVec 1)
    (size : BitVec 2) :
    Model.{dec}
      rt rn imm (high +++ {lowbit}) size =
      (ArmFull.Functions.__ArmCertEndOfDecode () >>= fun _ =>
        orderedModel {load} rn rt imm
          (IsaWitness.Forms.Impl.Forms.SimdFpUnsigned.transferSize high size) :
        ArmFull.SailM Unit) := by
  have opTag : (Model.MemOp.{memop[1:]} != .MemOp_PREFETCH) = true := by decide
  rcases bit1_cases high with rfl | rfl <;>
    rcases bit2_cases size with rfl | rfl | rfl | rfl <;>
    simp (config := {{decide := true}}) only [
    Model.{dec},
      orderedModel,
      IsaWitness.Forms.Impl.Forms.SimdFpUnsigned.transferSize,
      IsaWitness.Forms.Impl.LdstKit.structureOp,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.bits,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.bytes,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.scale, toIndex, tagRN,
      IsaWitness.Forms.Impl.Forms.SimdFpOrdered.target, opTag, Nat.reducePow, Nat.reduceMul,
      ArmFull.assert, Sail.ConcurrencyInterfaceV1.PreSail.assert, pure_bind, bind_assoc,
      Bool.false_eq_true, Bool.true_eq, Bool.false_or, Bool.true_or, Bool.true_and,
      ↓reduceIte] <;> rfl

theorem step : FormData.Step IsaWitness.Forms.Impl.Forms.SimdFpOrdered.{name}.data := by
  unfold FormData.Step
  simp only [IsaWitness.Forms.Impl.Forms.SimdFpOrdered.{name}.data, Bool.false_eq_true, ↓reduceIte]
  refine memBtiStep (m := model) rfl ?_ ?_
  · intro real _ x pc s ready
    rw [binding x real pc s ready]
    exact congrFun (decodeFields x.rt x.rn x.imm x.high x.size) _
  · intro x s ready
    dsimp only [IsaWitness.Forms.Impl.Forms.SimdFpOrdered.{name}.exec]
    unfold model orderedModel IsaWitness.Forms.Impl.Forms.SimdFpOrdered.{name}.program
      IsaWitness.Forms.Impl.Forms.SimdFpOrdered.orderedProg
    cases IsaWitness.Forms.Impl.Forms.SimdFpUnsigned.transferSize x.high x.size
    · rw [hRun1.run_raise]; rfl
    · exact orderedVector_run _ {load} x.rn _ _ s ready

end {name}
""")
    out.append("end Ordered\n")

    # 3. SimdFpRegister (Ldr, Str)
    out.append("""\
/-! ### 3. `SimdFpRegister` (2 forms: `Ldr`, `Str`) -/
namespace Register

private theorem optionInvalid_eq (bits : BitVec 3) :
    ((BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access bits 1])) == 0#1) =
      IsaWitness.Forms.Impl.Forms.SimdFpRegister.optionInvalid bits := rfl

private theorem decodeExtend (optionBits : BitVec 3) :
    ArmFull.Functions.DecodeRegExtend optionBits =
      pure (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind optionBits) := by
  have h : ∀ i : Fin 8, ArmFull.Functions.DecodeRegExtend (BitVec.ofNat 3 i.val) =
      pure (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind (BitVec.ofNat 3 i.val)) := by
    rintro ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, hi⟩ <;> first | rfl | omega
  have eq : BitVec.ofNat 3 optionBits.toNat = optionBits := by simp
  simpa [eq] using h ⟨optionBits.toNat, optionBits.isLt⟩

private def registerModel (load : Bool) (rn rm rt : BitVec 5) (optionBits : BitVec 3)
    (scaleBit : BitVec 1) (size : Option VTS) : ArmFull.SailM Unit :=
  match size with
  | none => Sail.ConcurrencyInterfaceV1.PreSail.sailThrow (.Error_Undefined ())
  | some w =>
      if IsaWitness.Forms.Impl.Forms.SimdFpRegister.optionInvalid optionBits then
        Sail.ConcurrencyInterfaceV1.PreSail.sailThrow (.Error_Undefined ())
      else
        ArmFull.Functions.execute_aarch64_instrs_memory_single_simdfp_register w.bits
          (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind optionBits) rm.toNat
          (IsaWitness.Forms.Impl.LdstKit.registerMemOp load) rn.toNat false false
          (IsaWitness.Forms.Impl.LdstKit.registerShift w (scaleBit == 1#1))
          (IsaWitness.Forms.Impl.Forms.SimdFpRegister.target rt).val true false

private theorem registerProg_run (load : Bool) (rn rm rt : BitVec 5) (optionBits : BitVec 3)
    (scaleBit : BitVec 1) (size : Option VTS) (s : State) (ready : MemReady s) :
    registerModel load rn rm rt optionBits scaleBit size s =
      (IsaWitness.Forms.Impl.Forms.SimdFpRegister.registerProg load rn rm rt optionBits scaleBit
        size).run s := by
  cases size with
  | none =>
    unfold registerModel IsaWitness.Forms.Impl.Forms.SimdFpRegister.registerProg
    rw [hRun1.run_raise]; rfl
  | some w =>
    by_cases bad : IsaWitness.Forms.Impl.Forms.SimdFpRegister.optionInvalid optionBits = true
    · simp only [registerModel, IsaWitness.Forms.Impl.Forms.SimdFpRegister.registerProg, bad,
        Bool.false_eq_true, ↓reduceIte]
      rw [hRun1.run_raise]; rfl
    · simpa only [registerModel, IsaWitness.Forms.Impl.Forms.SimdFpRegister.registerProg, bad,
        Bool.false_eq_true, ↓reduceIte] using
        registerVector_run w load rn rm (IsaWitness.Forms.Impl.Forms.SimdFpRegister.target rt)
          (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind optionBits) (scaleBit == 1#1) s ready
""")

    reg_specs = [
        ("Ldr", "true", "1#1", 665, "0x3F600C00#32", "0x3C600800#32", 6, 17, 40,
         "decode_ldr_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register"),
        ("Str", "false", "0#1", 666, "0x3F600C00#32", "0x3C200800#32", 6, 18, 40,
         "decode_str_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register"),
    ]
    for name, load, lowbit, see, mask, val, seg, arm, arm_len, dec in reg_specs:
        ft = f"IsaWitness.Forms.Impl.Forms.SimdFpRegister.{name}.Fields"
        enc = f"IsaWitness.Forms.Impl.Forms.SimdFpRegister.{name}.encode"
        out.append(f"""\
namespace {name}

private abbrev F := {ft}
private abbrev enc := {enc}

{FIELD_LEMMA.format(name="size", enc_full=enc, lo=30, w=2, rhs="x.size")}

{FIELD_LEMMA.format(name="opc", enc_full=enc, lo=22, w=2, rhs=f"(x.high +++ {lowbit})")}

{FIELD_LEMMA.format(name="rm", enc_full=enc, lo=16, w=5, rhs="x.rm")}

{FIELD_LEMMA.format(name="opt", enc_full=enc, lo=13, w=3, rhs="x.optionBits")}

{FIELD_LEMMA.format(name="scale", enc_full=enc, lo=12, w=1, rhs="x.scaleBit")}

{FIELD_LEMMA.format(name="rn", enc_full=enc, lo=5, w=5, rhs="x.rn")}

{FIELD_LEMMA.format(name="rt", enc_full=enc, lo=0, w=5, rhs="x.rt")}

{MASK_LEMMA.format(enc_full=enc, mask=mask, val=val)}

{BINDING_TMPL.format(
    dec=dec,
    dec_args=f"x.rt x.rn x.scaleBit x.optionBits x.rm (x.high +++ {lowbit}) x.size",
    see=see, mask=mask, val=val, seg=seg, arm=arm, arm_len=arm_len,
    slice_args=fmt_slice_args([(0, 5), (5, 5), (12, 1), (13, 3), (16, 5), (22, 2), (30, 2)]),
    field_lemmas="field_rt, field_rn, field_scale, field_opt, field_rm, field_opc, field_size"
)}

private def model (x : F) : ArmFull.SailM Unit :=
  registerModel {load} x.rn x.rm x.rt x.optionBits x.scaleBit
    (IsaWitness.Forms.Impl.Forms.SimdFpUnsigned.transferSize x.high x.size)

private theorem decodeFields (rt rn rm : BitVec 5) (scaleBit : BitVec 1) (optionBits : BitVec 3)
    (high : BitVec 1) (size : BitVec 2) :
    Model.{dec} rt rn scaleBit optionBits rm (high +++ {lowbit}) size =
      (ArmFull.Functions.__ArmCertEndOfDecode () >>= fun _ =>
        registerModel {load} rn rm rt optionBits scaleBit
          (IsaWitness.Forms.Impl.Forms.SimdFpUnsigned.transferSize high size) :
        ArmFull.SailM Unit) := by
  rcases bit1_cases high with rfl | rfl <;>
    rcases bit2_cases size with rfl | rfl | rfl | rfl <;>
    rcases bit1_cases scaleBit with rfl | rfl <;>
    by_cases bad : IsaWitness.Forms.Impl.Forms.SimdFpRegister.optionInvalid optionBits = true <;>
    simp (config := {{decide := true}}) only [Model.{dec}, registerModel,
      IsaWitness.Forms.Impl.Forms.SimdFpUnsigned.transferSize,
      IsaWitness.Forms.Impl.LdstKit.registerMemOp, IsaWitness.Forms.Impl.LdstKit.registerShift,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.bits,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.bytes,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.scale, toIndex,
      IsaWitness.Forms.Impl.Forms.SimdFpRegister.target, optionInvalid_eq, decodeExtend, bad,
      Nat.reducePow, Nat.reduceMul, ArmFull.assert, Sail.ConcurrencyInterfaceV1.PreSail.assert,
      pure_bind, bind_assoc, Bool.false_eq_true, Bool.true_eq, Bool.false_or, Bool.true_or,
      Bool.true_and, ↓reduceIte] <;> rfl

theorem step : FormData.Step IsaWitness.Forms.Impl.Forms.SimdFpRegister.{name}.data := by
  unfold FormData.Step
  simp only [IsaWitness.Forms.Impl.Forms.SimdFpRegister.{name}.data, Bool.false_eq_true,
    ↓reduceIte]
  refine memBtiStep (m := model) rfl ?_ ?_
  · intro real _ x pc s ready
    rw [binding x real pc s ready]
    exact congrFun (decodeFields x.rt x.rn x.rm x.scaleBit x.optionBits x.high x.size) _
  · intro x s ready
    exact registerProg_run {load} x.rn x.rm x.rt x.optionBits x.scaleBit
      (IsaWitness.Forms.Impl.Forms.SimdFpUnsigned.transferSize x.high x.size) s ready

end {name}
""")
    out.append("end Register\n")

    # 4. SimdFpUnsigned (Ldr, Str)
    out.append("/-! ### 4. `SimdFpUnsigned` (2 forms: `Ldr`, `Str`) -/\nnamespace Unsigned\n")
    uns_specs = [
        ("Ldr", ".MemOp_LOAD", "ldrVectorU_run", "1#1", 620, "0x3F400000#32", "0x3D400000#32",
         5, 18, 46, "decode_ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned"),
        ("Str", ".MemOp_STORE", "strVectorU_run", "0#1", 623, "0x3F400000#32", "0x3D000000#32",
         5, 21, 46, "decode_str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned"),
    ]
    for name, memop, runner, lowbit, see, mask, val, seg, arm, arm_len, dec in uns_specs:
        ft = f"IsaWitness.Forms.Impl.Forms.SimdFpUnsigned.{name}.Fields"
        enc = f"IsaWitness.Forms.Impl.Forms.SimdFpUnsigned.{name}.encode"
        out.append(f"""\
namespace {name}

private abbrev F := {ft}
private abbrev enc := {enc}

{FIELD_LEMMA.format(name="size", enc_full=enc, lo=30, w=2, rhs="x.size")}

{FIELD_LEMMA.format(name="opc", enc_full=enc, lo=22, w=2, rhs=f"(x.high +++ {lowbit})")}

{FIELD_LEMMA.format(name="imm", enc_full=enc, lo=10, w=12, rhs="x.imm")}

{FIELD_LEMMA.format(name="rn", enc_full=enc, lo=5, w=5, rhs="x.rn")}

{FIELD_LEMMA.format(name="rt", enc_full=enc, lo=0, w=5, rhs="x.rt")}

{MASK_LEMMA.format(enc_full=enc, mask=mask, val=val)}

{BINDING_TMPL.format(
    dec=dec,
    dec_args=f"x.rt x.rn x.imm (x.high +++ {lowbit}) x.size",
    see=see, mask=mask, val=val, seg=seg, arm=arm, arm_len=arm_len,
    slice_args=fmt_slice_args([(0, 5), (5, 5), (10, 12), (22, 2), (30, 2)]),
    field_lemmas="field_rt, field_rn, field_imm, field_opc, field_size"
)}

private def model (x : F) : ArmFull.SailM Unit :=
  match IsaWitness.Forms.Impl.Forms.SimdFpUnsigned.transferSize x.high x.size with
  | none => Sail.ConcurrencyInterfaceV1.PreSail.sailThrow (.Error_Undefined ())
  | some w =>
      ArmFull.Functions.execute_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx
        w.bits Model.MemOp.{memop[1:]} x.rn.toNat false
        (IsaWitness.Forms.Impl.Forms.SimdFpUnsigned.offset w x.imm) false
        (IsaWitness.Forms.Impl.Forms.SimdFpUnsigned.{name}.target x.rt).val (x.rn.toNat != 31)
        false

private theorem decodeFields (rt rn : BitVec 5) (imm : BitVec 12) (high : BitVec 1)
    (size : BitVec 2) :
    Model.{dec} rt rn imm (high +++ {lowbit}) size =
      (ArmFull.Functions.__ArmCertEndOfDecode () >>= fun _ =>
        model ⟨size, high, imm, rn, rt⟩ : ArmFull.SailM Unit) := by
  have tag : ((Model.MemOp.{memop[1:]} != .MemOp_PREFETCH) &&
      (false || (rn.toNat : Int) != 31)) = (rn.toNat != 31) := by
    simp only [Bool.false_or, tagRN,
      show (Model.MemOp.{memop[1:]} != .MemOp_PREFETCH) = true by decide, Bool.true_and]
  rcases bit1_cases high with rfl | rfl <;>
    rcases bit2_cases size with rfl | rfl | rfl | rfl <;>
    simp (config := {{decide := true}}) only [Model.{dec}, model,
      IsaWitness.Forms.Impl.Forms.SimdFpUnsigned.transferSize,
      IsaWitness.Forms.Impl.Forms.SimdFpUnsigned.offset,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.bits,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.bytes,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.scale, toIndex,
      IsaWitness.Forms.Impl.Forms.SimdFpUnsigned.{name}.target, Nat.reducePow, Nat.reduceMul,
      tag, ArmFull.assert, Sail.ConcurrencyInterfaceV1.PreSail.assert, pure_bind, bind_assoc,
      Bool.not_false, Bool.false_eq_true, Bool.true_eq, ↓reduceIte] <;> rfl

theorem step : FormData.Step IsaWitness.Forms.Impl.Forms.SimdFpUnsigned.{name}.data := by
  unfold FormData.Step
  simp only [IsaWitness.Forms.Impl.Forms.SimdFpUnsigned.{name}.data, Bool.false_eq_true,
    ↓reduceIte]
  refine memBtiStep (m := model) rfl ?_ ?_
  · intro real _ x pc s ready
    rw [binding x real pc s ready]
    exact congrFun (decodeFields x.rt x.rn x.imm x.high x.size) _
  · intro x s ready
    dsimp only [IsaWitness.Forms.Impl.Forms.SimdFpUnsigned.{name}.exec]
    unfold model IsaWitness.Forms.Impl.Forms.SimdFpUnsigned.{name}.program
    cases IsaWitness.Forms.Impl.Forms.SimdFpUnsigned.transferSize x.high x.size
    · rw [hRun1.run_raise]; rfl
    · exact {runner} _ x.rn _ _ s ready

end {name}
""")
    out.append("end Unsigned\n\nend IsaWitness.ModelIface.Decode.FormsStep.SimdFpSingleForms\n")
    return "\n".join(out)


def emit_immediate_forms():
    out = [f"""\
/- SPDX-License-Identifier: Apache-2.0 -/
module
{COMMON_IMPORTS}
public import IsaWitness.Forms.SimdFpImmediate.Data
public import IsaWitness.Forms.SimdFpImmediate.Table0

/-!
# `IsaWitness.ModelIface.Decode.FormsStep.SimdFpImmediateForms` (D934 / D937 / D969)

Generated by `tools/forms/ct1gen/gen_simdfp_forms.py`.
Ports `FormData.Step` for all 6 `SimdFpImmediate` forms:
`LdrPost`, `LdrPre`, `Ldur`, `StrPost`, `StrPre`, `Stur`.
-/

@[expose] public noncomputable section
open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Std.MemStep
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.FormsStep.SimdFpBaseKernel
open IsaWitness.ModelIface.Decode.FormsStep.SimdFpImmRegKernel
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithDotKernel (bit1_cases bit2_cases)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.SimdFpImmediateForms

{COMMON_VARS}

private theorem toIndex (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp

private theorem tagRN (r : BitVec 5) : ((r.toNat : Int) != 31) = (r.toNat != 31) := by
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne]
  omega

private theorem memBtiStep {{f : Form}} {{α : Type}}
    {{exec : IsaWitness.Forms.Impl.BtiStep.ExecSpec α}}
    {{enc : α → BitVec 32}} {{m : α → ArmFull.SailM Unit}} {{see : Int}}
    (hsee : see = f.seeIndex)
    (hdec : ∀ (real : Type) [Sail.SailReal real] (x : α) (pc : Int) (s : State),
      (Model.Register.SEE.get s.regs <b see) = true →
      (ArmFull.Functions.__DecodeA64 (real := real) pc (enc x) : ArmFull.SailM Unit) s =
        (do ArmFull.Functions.__ArmCertEndOfDecode (); m x : ArmFull.SailM Unit)
          {{ s with regs := Model.Register.SEE.set see s.regs }})
    (hrun : ∀ (x : α) (s : State), MemReady s → m x s = (exec.prog x).run s) :
    ∀ c ∈ IsaWitness.Forms.Impl.BtiStep.cases exec f.seeIndex [],
      ∀ (real : Type) [Sail.SailReal real] (x : α) (pc : Int) (s : State),
      UserReady f s → c.ctx.Holds s.regs →
      (ArmFull.Functions.__DecodeA64 (real := real) pc (enc x) : ArmFull.SailM Unit) s =
        (c.prog real x).run s := by
  intro c hc real _ x pc s ready hsat
  simp only [IsaWitness.Forms.Impl.BtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  have hmr := hMS.memReady_decode f.seeIndex [] (hMS.memReady_of ready)
  have hmr' : MemReady {{ s with regs := Model.Register.SEE.set f.seeIndex s.regs }} := by
    simpa [BtiStep.bumpsState] using hmr
  rcases hc with rfl | rfl
  · have hb : featureAt ({{ s with regs := Model.Register.SEE.set f.seeIndex s.regs }}).regs
        .FEAT_BTI = false := by
      have h0 := hsat (.feature .FEAT_BTI false) (by simp [IsaWitness.Forms.Impl.BtiStep.caseOff])
      simpa [Atom.holds, beq_iff_eq, featureAt] using h0
    rw [hdec real x pc s (hsee ▸ hBTI.ready_see f s ready), hsee]
    change EStateM.bind (ArmFull.Functions.__ArmCertEndOfDecode ()) (fun _ => m x) _ =
      (BtiStep.decodePrefix f.seeIndex [] (EodCases.eodW false (exec.prog x))).run s
    rw [BtiStep.decodePrefix, hRun1.run_setRegs]
    exact hEC.eod_bind false (m x) (exec.prog x) _ hb hmr'.nRW hmr'.aa64el0 (hrun x _ hmr')
  · have hb : featureAt ({{ s with regs := Model.Register.SEE.set f.seeIndex s.regs }}).regs
        .FEAT_BTI = true := by
      have h0 := hsat (.feature .FEAT_BTI true) (by simp [IsaWitness.Forms.Impl.BtiStep.caseOn])
      simpa [Atom.holds, beq_iff_eq, featureAt] using h0
    rw [hdec real x pc s (hsee ▸ hBTI.ready_see f s ready), hsee]
    change EStateM.bind (ArmFull.Functions.__ArmCertEndOfDecode ()) (fun _ => m x) _ =
      (BtiStep.decodePrefix f.seeIndex [] (EodCases.eodW true (exec.prog x))).run s
    rw [BtiStep.decodePrefix, hRun1.run_setRegs]
    exact hEC.eod_bind true (m x) (exec.prog x) _ hb hmr'.nRW hmr'.aa64el0 (hrun x _ hmr')

private def immediateModel (mode : VIM) (load : Bool) (rt rn : BitVec 5) (imm : BitVec 9)
    (size : Option VTS) : ArmFull.SailM Unit :=
  match size with
  | none => Sail.ConcurrencyInterfaceV1.PreSail.sailThrow (.Error_Undefined ())
  | some w =>
      frozenSignedVector mode w load rn (IsaWitness.Forms.Impl.Forms.SimdFpImmediate.target rt)
        (sign_extend imm 64)

private theorem immediate_run (mode : VIM) (load : Bool) (rt rn : BitVec 5) (imm : BitVec 9)
    (size : Option VTS) (s : State) (ready : MemReady s) :
    immediateModel mode load rt rn imm size s =
      (IsaWitness.Forms.Impl.Forms.SimdFpImmediate.immediateProg mode load rt rn imm size).run s := by
  cases size
  · unfold immediateModel IsaWitness.Forms.Impl.Forms.SimdFpImmediate.immediateProg
    rw [hRun1.run_raise]; rfl
  · exact signedVector_run mode _ load rn _ _ s ready
"""]

    imm_specs = [
        ("LdrPost", ".postIndexed", "true", "1#1", "MemOp_LOAD", 618,
         "0x3F600C00#32", "0x3C400400#32", 5, 16, 46,
         "decode_ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx"),
        ("LdrPre", ".preIndexed", "true", "1#1", "MemOp_LOAD", 619,
         "0x3F600C00#32", "0x3C400C00#32", 5, 17, 46,
         "decode_ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_pre_idx"),
        ("Ldur", ".unscaled", "true", "1#1", "MemOp_LOAD", 678,
         "0x3F600C00#32", "0x3C400000#32", 6, 30, 40,
         "decode_ldur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal"),
        ("StrPost", ".postIndexed", "false", "0#1", "MemOp_STORE", 621,
         "0x3F600C00#32", "0x3C000400#32", 5, 19, 46,
         "decode_str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx"),
        ("StrPre", ".preIndexed", "false", "0#1", "MemOp_STORE", 622,
         "0x3F600C00#32", "0x3C000C00#32", 5, 20, 46,
         "decode_str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_pre_idx"),
        ("Stur", ".unscaled", "false", "0#1", "MemOp_STORE", 679,
         "0x3F600C00#32", "0x3C000000#32", 6, 31, 40,
         "decode_stur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal"),
    ]
    for name, mode, load, lowbit, memop, see, mask, val, seg, arm, arm_len, dec in imm_specs:
        ft = f"IsaWitness.Forms.Impl.Forms.SimdFpImmediate.{name}.Fields"
        enc = f"IsaWitness.Forms.Impl.Forms.SimdFpImmediate.{name}.encode"
        out.append(f"""\
namespace {name}

private abbrev F := {ft}
private abbrev enc := {enc}

{FIELD_LEMMA.format(name="size", enc_full=enc, lo=30, w=2, rhs="x.size")}

{FIELD_LEMMA.format(name="opc", enc_full=enc, lo=22, w=2, rhs=f"(x.high +++ {lowbit})")}

{FIELD_LEMMA.format(name="imm", enc_full=enc, lo=12, w=9, rhs="x.imm")}

{FIELD_LEMMA.format(name="rn", enc_full=enc, lo=5, w=5, rhs="x.rn")}

{FIELD_LEMMA.format(name="rt", enc_full=enc, lo=0, w=5, rhs="x.rt")}

{MASK_LEMMA.format(enc_full=enc, mask=mask, val=val)}

{BINDING_TMPL.format(
    dec=dec,
    dec_args=f"x.rt x.rn x.imm (x.high +++ {lowbit}) x.size",
    see=see, mask=mask, val=val, seg=seg, arm=arm, arm_len=arm_len,
    slice_args=fmt_slice_args([(0, 5), (5, 5), (12, 9), (22, 2), (30, 2)]),
    field_lemmas="field_rt, field_rn, field_imm, field_opc, field_size"
)}

private def model (x : F) : ArmFull.SailM Unit :=
  immediateModel {mode} {load} x.rt x.rn x.imm
    (IsaWitness.Forms.Impl.Forms.SimdFpUnsigned.transferSize x.high x.size)

private theorem decodeFields (rt rn : BitVec 5) (imm : BitVec 9) (high : BitVec 1)
    (size : BitVec 2) :
    Model.{dec}
      rt rn imm (high +++ {lowbit}) size =
      (ArmFull.Functions.__ArmCertEndOfDecode () >>= fun _ =>
        immediateModel {mode} {load} rt rn imm
          (IsaWitness.Forms.Impl.Forms.SimdFpUnsigned.transferSize high size) :
        ArmFull.SailM Unit) := by
  have opTag : (Model.MemOp.{memop} != .MemOp_PREFETCH) = true := by decide
  rcases bit1_cases high with rfl | rfl <;>
    rcases bit2_cases size with rfl | rfl | rfl | rfl <;>
    simp (config := {{decide := true}}) only [
      Model.{dec}, immediateModel,
      IsaWitness.Forms.Impl.Forms.SimdFpUnsigned.transferSize, frozenSignedVector,
      IsaWitness.Forms.Impl.LdstKit.VectorImmediateMode.tag,
      IsaWitness.Forms.Impl.LdstKit.VectorImmediateMode.addressing,
      IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing.postIndex,
      IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing.writeback,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.bits,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.bytes,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.scale, toIndex, tagRN,
      IsaWitness.Forms.Impl.Forms.SimdFpImmediate.target, opTag, Nat.reducePow, Nat.reduceMul,
      ArmFull.assert, Sail.ConcurrencyInterfaceV1.PreSail.assert, pure_bind, bind_assoc,
      Bool.false_eq_true, Bool.true_eq, Bool.false_or, Bool.true_or, Bool.true_and,
      ↓reduceIte] <;> rfl

theorem step : FormData.Step IsaWitness.Forms.Impl.Forms.SimdFpImmediate.{name}.data := by
  unfold FormData.Step
  simp only [IsaWitness.Forms.Impl.Forms.SimdFpImmediate.{name}.data, Bool.false_eq_true,
    ↓reduceIte]
  refine memBtiStep (m := model) rfl ?_ ?_
  · intro real _ x pc s ready
    rw [binding x real pc s ready]
    exact congrFun (decodeFields x.rt x.rn x.imm x.high x.size) _
  · intro x s ready
    exact immediate_run {mode} {load} x.rt x.rn x.imm
      (IsaWitness.Forms.Impl.Forms.SimdFpUnsigned.transferSize x.high x.size) s ready

end {name}
""")
    out.append("end IsaWitness.ModelIface.Decode.FormsStep.SimdFpImmediateForms\n")
    return "\n".join(out)


def emit_pair_forms():
    out = [f"""\
/- SPDX-License-Identifier: Apache-2.0 -/
module
{COMMON_IMPORTS}
public import IsaWitness.ModelIface.Decode.FormsStep.SimdFpPairKernel
public import IsaWitness.Forms.SimdFpPair.Data
public import IsaWitness.Forms.SimdFpPair.Table0

/-!
# `IsaWitness.ModelIface.Decode.FormsStep.SimdFpPairForms` (D934 / D937 / D969)

Generated by `tools/forms/ct1gen/gen_simdfp_forms.py`.
Ports `FormData.Step` for all 8 `SimdFpPair` forms:
- Loads (4): `Ldnp`, `LdpOffset`, `LdpPost`, `LdpPre`
- Stores (4): `Stnp`, `StpOffset`, `StpPost`, `StpPre`
-/

@[expose] public noncomputable section
open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Std.MemStep
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.FormsStep.SimdFpBaseKernel
open IsaWitness.ModelIface.Decode.FormsStep.SimdFpImmRegKernel
open IsaWitness.ModelIface.Decode.FormsStep.SimdFpPairKernel
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithDotKernel (bit2_cases)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.SimdFpPairForms

{COMMON_VARS}

private theorem toIndex (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp

private theorem tagRN (r : BitVec 5) : ((r.toNat : Int) != 31) = (r.toNat != 31) := by
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne]
  omega

private theorem memBtiStep {{f : Form}} {{α : Type}}
    {{exec : IsaWitness.Forms.Impl.BtiStep.ExecSpec α}}
    {{enc : α → BitVec 32}} {{m : α → ArmFull.SailM Unit}} {{see : Int}}
    (hsee : see = f.seeIndex)
    (hdec : ∀ (real : Type) [Sail.SailReal real] (x : α) (pc : Int) (s : State),
      (Model.Register.SEE.get s.regs <b see) = true →
      (ArmFull.Functions.__DecodeA64 (real := real) pc (enc x) : ArmFull.SailM Unit) s =
        (do ArmFull.Functions.__ArmCertEndOfDecode (); m x : ArmFull.SailM Unit)
          {{ s with regs := Model.Register.SEE.set see s.regs }})
    (hrun : ∀ (x : α) (s : State), MemReady s → m x s = (exec.prog x).run s) :
    ∀ c ∈ IsaWitness.Forms.Impl.BtiStep.cases exec f.seeIndex [],
      ∀ (real : Type) [Sail.SailReal real] (x : α) (pc : Int) (s : State),
      UserReady f s → c.ctx.Holds s.regs →
      (ArmFull.Functions.__DecodeA64 (real := real) pc (enc x) : ArmFull.SailM Unit) s =
        (c.prog real x).run s := by
  intro c hc real _ x pc s ready hsat
  simp only [IsaWitness.Forms.Impl.BtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  have hmr := hMS.memReady_decode f.seeIndex [] (hMS.memReady_of ready)
  have hmr' : MemReady {{ s with regs := Model.Register.SEE.set f.seeIndex s.regs }} := by
    simpa [BtiStep.bumpsState] using hmr
  rcases hc with rfl | rfl
  · have hb : featureAt ({{ s with regs := Model.Register.SEE.set f.seeIndex s.regs }}).regs
        .FEAT_BTI = false := by
      have h0 := hsat (.feature .FEAT_BTI false) (by simp [IsaWitness.Forms.Impl.BtiStep.caseOff])
      simpa [Atom.holds, beq_iff_eq, featureAt] using h0
    rw [hdec real x pc s (hsee ▸ hBTI.ready_see f s ready), hsee]
    change EStateM.bind (ArmFull.Functions.__ArmCertEndOfDecode ()) (fun _ => m x) _ =
      (BtiStep.decodePrefix f.seeIndex [] (EodCases.eodW false (exec.prog x))).run s
    rw [BtiStep.decodePrefix, hRun1.run_setRegs]
    exact hEC.eod_bind false (m x) (exec.prog x) _ hb hmr'.nRW hmr'.aa64el0 (hrun x _ hmr')
  · have hb : featureAt ({{ s with regs := Model.Register.SEE.set f.seeIndex s.regs }}).regs
        .FEAT_BTI = true := by
      have h0 := hsat (.feature .FEAT_BTI true) (by simp [IsaWitness.Forms.Impl.BtiStep.caseOn])
      simpa [Atom.holds, beq_iff_eq, featureAt] using h0
    rw [hdec real x pc s (hsee ▸ hBTI.ready_see f s ready), hsee]
    change EStateM.bind (ArmFull.Functions.__ArmCertEndOfDecode ()) (fun _ => m x) _ =
      (BtiStep.decodePrefix f.seeIndex [] (EodCases.eodW true (exec.prog x))).run s
    rw [BtiStep.decodePrefix, hRun1.run_setRegs]
    exact hEC.eod_bind true (m x) (exec.prog x) _ hb hmr'.nRW hmr'.aa64el0 (hrun x _ hmr')

private theorem occLabel_run (site : Nat) (s : State) :
    (Sail.ConcurrencyInterfaceV1.PreSail.occLabel site : ArmFull.SailM _) s =
      .ok (nextLabel site s) (bumpState site s) :=
  rfl

private def pairOverlapModelImpl (overlap : Bool)
    (m : IsaWitness.Forms.Impl.LdstKit.PairAction → ArmFull.SailM Unit) : ArmFull.SailM Unit :=
  if overlap then do
    let label ← Sail.ConcurrencyInterfaceV1.PreSail.occLabel 1197
    let rank ← Sail.ConcurrencyInterfaceV1.PreSail.undefined_range_at label 0 2
    m (IsaWitness.Forms.Impl.LdstKit.pairAction rank)
  else m (.transfer false)

private theorem pairOverlap_run_impl (overlap : Bool)
    (m : IsaWitness.Forms.Impl.LdstKit.PairAction → ArmFull.SailM Unit)
    (k : IsaWitness.Forms.Impl.LdstKit.PairAction → Prog) (s : State)
    (after : ∀ action t, t.regs = s.regs → m action t = (k action).run t) :
    pairOverlapModelImpl overlap m s =
      (IsaWitness.Forms.Impl.LdstKit.pairOverlap overlap k).run s := by
  cases overlap
  · exact after _ s rfl
  · have ready : (bumpState 1197 s).regs = s.regs := rfl
    simp only [IsaWitness.Forms.Impl.LdstKit.pairOverlap, pairOverlapModelImpl, Bool.true_eq,
      ↓reduceIte, hRun1.run_choose, occLabel_run, Undef.run, Bind.bind, EStateM.bind,
      Sail.ConcurrencyInterfaceV1.PreSail.undefined_range_at,
      Sail.ConcurrencyInterfaceV1.PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      Pure.pure, EStateM.pure, show (0 : Int) ≤ 2 by decide, ite_true]
    exact after _ (bumpState 1197 s) ready

private theorem pairOverlapModel_eq_impl (overlap : Bool) (m : Bool → ArmFull.SailM Unit)
    (message : String) :
    pairOverlapModelImpl overlap (fun
      | .transfer unknown => do ArmFull.Functions.__ArmCertEndOfDecode (); m unknown
      | .undefined => do
          ArmFull.Functions.__ArmCertEndOfDecode ()
          Sail.ConcurrencyInterfaceV1.PreSail.sailThrow (.Error_Undefined ())
      | .stop => do
          ArmFull.Functions.__ArmCertEndOfDecode ()
          ArmFull.Functions.EndOfInstruction ()) =
    (do
      let unknown ← ((do
        if overlap then
          let c ← ArmFull.Functions.ConstrainUnpredictable .Unpredictable_LDPOVERLAP
          ArmFull.assert
              ((c == .Constraint_UNKNOWN) || ((c == .Constraint_UNDEF) || (c == .Constraint_NOP)))
            message
          match c with
          | .Constraint_UNKNOWN => pure true
          | .Constraint_UNDEF => do
            ArmFull.Functions.__ArmCertEndOfDecode ()
            Sail.ConcurrencyInterfaceV1.PreSail.sailThrow (.Error_Undefined ())
          | .Constraint_NOP => do
            ArmFull.Functions.__ArmCertEndOfDecode ()
            ArmFull.Functions.EndOfInstruction ()
            pure false
          | _ => pure false
        else pure false) : ArmFull.SailM Bool)
      ArmFull.Functions.__ArmCertEndOfDecode ()
      m unknown : ArmFull.SailM Unit) := by
  cases overlap
  · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, pairOverlapModelImpl]
  · simp only [pairOverlapModelImpl, ArmFull.Functions.ConstrainUnpredictable,
      ArmFull.Functions.C47PickLDPOVERLAP, Bool.true_eq, ↓reduceIte, map_eq_pure_bind,
      bind_assoc, pure_bind]
    congr 1
    funext _label
    congr 1
    funext rank
    by_cases r0 : (Sail.Int.toNatChecked rank == 0) = true
    · simp only [r0, IsaWitness.Forms.Impl.LdstKit.pairAction, ↓reduceIte, ArmFull.assert,
        Sail.ConcurrencyInterfaceV1.PreSail.assert, Bool.or_true, Bool.true_eq, pure_bind,
        bind_assoc, ArmFull.Functions.EndOfInstruction]
      rfl
    · by_cases r1 : (Sail.Int.toNatChecked rank == 1) = true
      · simp only [r0, r1, IsaWitness.Forms.Impl.LdstKit.pairAction, ↓reduceIte, ArmFull.assert,
          Sail.ConcurrencyInterfaceV1.PreSail.assert, Bool.or_true, Bool.true_or, Bool.true_eq,
          Bool.false_eq_true, pure_bind, bind_assoc, ArmFull.Functions.EndOfInstruction]
        rfl
      · simp only [r0, r1, IsaWitness.Forms.Impl.LdstKit.pairAction, ↓reduceIte, ArmFull.assert,
          Sail.ConcurrencyInterfaceV1.PreSail.assert, Bool.or_true, Bool.true_or, Bool.true_eq,
          Bool.false_eq_true, pure_bind, bind_assoc, ArmFull.Functions.EndOfInstruction]
        rfl

private def pairDecodeModel (mode : VPA) (rn rt rt2 : BitVec 5) (imm : BitVec 7)
    (opc : BitVec 2) : ArmFull.SailM Unit :=
  match IsaWitness.Forms.Impl.Forms.SimdFpPair.pairSize opc with
  | none => do
      ArmFull.Functions.__ArmCertEndOfDecode ()
      Sail.ConcurrencyInterfaceV1.PreSail.sailThrow (.Error_Undefined ())
  | some size =>
      pairOverlapModelImpl (IsaWitness.Forms.Impl.Forms.SimdFpPair.duplicates rt rt2)
        (fun action =>
          match action with
          | .transfer unknown => do
              ArmFull.Functions.__ArmCertEndOfDecode ()
              frozenVectorPair mode size .MemOp_LOAD rn
                (IsaWitness.Forms.Impl.Forms.SimdFpPair.pairRegister rt)
                (IsaWitness.Forms.Impl.Forms.SimdFpPair.pairRegister rt2)
                (IsaWitness.Forms.Impl.Forms.SimdFpPair.pairOffset size imm) unknown
          | .undefined => do
              ArmFull.Functions.__ArmCertEndOfDecode ()
              Sail.ConcurrencyInterfaceV1.PreSail.sailThrow (.Error_Undefined ())
          | .stop => do
              ArmFull.Functions.__ArmCertEndOfDecode ()
              ArmFull.Functions.EndOfInstruction ())

private theorem pairDecode_run (mode : VPA) (rn rt rt2 : BitVec 5) (imm : BitVec 7)
    (opc : BitVec 2) (bti : Bool) (s : State) (ready : MemReady s)
    (hb : featureAt s.regs .FEAT_BTI = bti) :
    pairDecodeModel mode rn rt rt2 imm opc s =
      (IsaWitness.Forms.Impl.Forms.SimdFpPair.pairDecodeProg mode rn rt rt2 imm opc bti).run s := by
  unfold pairDecodeModel IsaWitness.Forms.Impl.Forms.SimdFpPair.pairDecodeProg
  cases IsaWitness.Forms.Impl.Forms.SimdFpPair.pairSize opc with
  | none =>
    exact hEC.eod_bind bti _ _ s hb ready.nRW ready.aa64el0 (by rw [hRun1.run_raise]; rfl)
  | some size =>
    apply pairOverlap_run_impl
    intro action t same
    have ht := sameMemReady ready same
    have hbt : featureAt t.regs .FEAT_BTI = bti := by rw [same, hb]
    cases action with
    | transfer unknown =>
      exact hEC.eod_bind bti _ _ t hbt ht.nRW ht.aa64el0
        (ldrVectorPair_run mode size rn _ _ _ unknown t ht)
    | undefined =>
      exact hEC.eod_bind bti _ _ t hbt ht.nRW ht.aa64el0 (by rw [hRun1.run_raise]; rfl)
    | stop =>
      exact hEC.eod_bind bti _ _ t hbt ht.nRW ht.aa64el0
        (by rw [hRun1.run_raise]; rfl)

private theorem eodPairStep {{f : Form}} {{α : Type}}
    {{prog : Bool → α → Prog}} {{enc : α → BitVec 32}} {{m : α → ArmFull.SailM Unit}}
    {{see : Int}} (hsee : see = f.seeIndex)
    (hdec : ∀ (real : Type) [Sail.SailReal real] (x : α) (pc : Int) (s : State),
      (Model.Register.SEE.get s.regs <b see) = true →
      (ArmFull.Functions.__DecodeA64 (real := real) pc (enc x) : ArmFull.SailM Unit) s =
        m x {{ s with regs := Model.Register.SEE.set see s.regs }})
    (hrun : ∀ (bti : Bool) (x : α) (s : State), MemReady s →
      featureAt s.regs .FEAT_BTI = bti → m x s = (prog bti x).run s) :
    ∀ c ∈ IsaWitness.Forms.Impl.EodCases.cases prog f.seeIndex [],
      ∀ (real : Type) [Sail.SailReal real] (x : α) (pc : Int) (s : State),
      UserReady f s → c.ctx.Holds s.regs →
      (ArmFull.Functions.__DecodeA64 (real := real) pc (enc x) : ArmFull.SailM Unit) s =
        (c.prog real x).run s := by
  intro c hc real _ x pc s ready hsat
  simp only [IsaWitness.Forms.Impl.EodCases.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  have hmr := hMS.memReady_decode f.seeIndex [] (hMS.memReady_of ready)
  have hmr' : MemReady {{ s with regs := Model.Register.SEE.set f.seeIndex s.regs }} := by
    simpa [BtiStep.bumpsState] using hmr
  rcases hc with rfl | rfl
  · have hb : featureAt ({{ s with regs := Model.Register.SEE.set f.seeIndex s.regs }}).regs
        .FEAT_BTI = false := by
      have h0 := hsat (.feature .FEAT_BTI false) (by simp [IsaWitness.Forms.Impl.EodCases.caseB])
      simpa [Atom.holds, beq_iff_eq, featureAt] using h0
    rw [hdec real x pc s (hsee ▸ hBTI.ready_see f s ready), hsee]
    change m x _ = (BtiStep.decodePrefix f.seeIndex [] (prog false x)).run s
    rw [BtiStep.decodePrefix, hRun1.run_setRegs]
    exact hrun false x _ hmr' hb
  · have hb : featureAt ({{ s with regs := Model.Register.SEE.set f.seeIndex s.regs }}).regs
        .FEAT_BTI = true := by
      have h0 := hsat (.feature .FEAT_BTI true) (by simp [IsaWitness.Forms.Impl.EodCases.caseB])
      simpa [Atom.holds, beq_iff_eq, featureAt] using h0
    rw [hdec real x pc s (hsee ▸ hBTI.ready_see f s ready), hsee]
    change m x _ = (BtiStep.decodePrefix f.seeIndex [] (prog true x)).run s
    rw [BtiStep.decodePrefix, hRun1.run_setRegs]
    exact hrun true x _ hmr' hb
"""]

    load_specs = [
        ("Ldnp", ".nonTemporal", 601, "0x3FC00000#32", "0x2C400000#32", 4, 25, 26,
         "decode_ldnp_fpsimd_aarch64_instrs_memory_pair_simdfp_no_alloc",
         "sail-inputs/15-instrs64.sail:31076.84-31076.85"),
        ("LdpPost", ".postIndexed", 603, "0x3FC00000#32", "0x2CC00000#32", 5, 1, 46,
         "decode_ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx",
         "sail-inputs/15-instrs64.sail:31231.84-31231.85"),
        ("LdpPre", ".preIndexed", 604, "0x3FC00000#32", "0x2DC00000#32", 5, 2, 46,
         "decode_ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_pre_idx",
         "sail-inputs/15-instrs64.sail:31280.84-31280.85"),
        ("LdpOffset", ".offset", 605, "0x3FC00000#32", "0x2D400000#32", 5, 3, 46,
         "decode_ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset",
         "sail-inputs/15-instrs64.sail:31329.84-31329.85"),
    ]
    for name, mode, see, mask, val, seg, arm, arm_len, dec, msg in load_specs:
        ft = f"IsaWitness.Forms.Impl.Forms.SimdFpPair.{name}.Fields"
        enc = f"IsaWitness.Forms.Impl.Forms.SimdFpPair.{name}.encode"
        out.append(f"""\
namespace {name}

private abbrev F := {ft}
private abbrev enc := {enc}

{FIELD_LEMMA.format(name="opc", enc_full=enc, lo=30, w=2, rhs="x.opc")}

{FIELD_LEMMA.format(name="l", enc_full=enc, lo=22, w=1, rhs="1#1")}

{FIELD_LEMMA.format(name="imm", enc_full=enc, lo=15, w=7, rhs="x.imm")}

{FIELD_LEMMA.format(name="rt2", enc_full=enc, lo=10, w=5, rhs="x.rt2")}

{FIELD_LEMMA.format(name="rn", enc_full=enc, lo=5, w=5, rhs="x.rn")}

{FIELD_LEMMA.format(name="rt", enc_full=enc, lo=0, w=5, rhs="x.rt")}

{MASK_LEMMA.format(enc_full=enc, mask=mask, val=val)}

{BINDING_TMPL.format(
    dec=dec,
    dec_args="x.rt x.rn x.rt2 x.imm 1#1 x.opc",
    see=see, mask=mask, val=val, seg=seg, arm=arm, arm_len=arm_len,
    slice_args=fmt_slice_args([(0, 5), (5, 5), (10, 5), (15, 7), (22, 1), (30, 2)]),
    field_lemmas="field_rt, field_rn, field_rt2, field_imm, field_l, field_opc"
)}

private def model (x : F) : ArmFull.SailM Unit :=
  pairDecodeModel {mode} x.rn x.rt x.rt2 x.imm x.opc

private theorem decodeFields (x : F) :
    Model.{dec} x.rt x.rn x.rt2 x.imm 1#1 x.opc = model x := by
  rcases x with ⟨opc, imm, rt2, rn, rt⟩
  rcases bit2_cases opc with rfl | rfl | rfl | rfl <;>
    simp (config := {{decide := true}}) only [Model.{dec}, model, pairDecodeModel,
      IsaWitness.Forms.Impl.Forms.SimdFpPair.pairSize,
      IsaWitness.Forms.Impl.Forms.SimdFpPair.pairOffset,
      IsaWitness.Forms.Impl.LdstKit.VectorPairSize.transfer,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.bits,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.bytes,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.scale,
      IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing.nonTemp,
      IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing.postIndex,
      IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing.writeback, frozenVectorPair, toIndex,
      tagRN, IsaWitness.Forms.Impl.Forms.SimdFpPair.pairRegister, Nat.reducePow, Nat.reduceMul,
      ArmFull.assert, Sail.ConcurrencyInterfaceV1.PreSail.assert, pure_bind, bind_assoc,
      Bool.not_false, Bool.false_eq_true, Bool.true_eq, Bool.true_and, Bool.false_and,
      Bool.false_or, Bool.true_or, ↓reduceIte]
  · exact (pairOverlapModel_eq_impl (IsaWitness.Forms.Impl.Forms.SimdFpPair.duplicates rt rt2)
      (fun unknown => frozenVectorPair {mode} .single .MemOp_LOAD rn
        (IsaWitness.Forms.Impl.Forms.SimdFpPair.pairRegister rt)
        (IsaWitness.Forms.Impl.Forms.SimdFpPair.pairRegister rt2)
        (IsaWitness.Forms.Impl.Forms.SimdFpPair.pairOffset .single imm) unknown)
      "{msg}").symm
  · exact (pairOverlapModel_eq_impl (IsaWitness.Forms.Impl.Forms.SimdFpPair.duplicates rt rt2)
      (fun unknown => frozenVectorPair {mode} .double .MemOp_LOAD rn
        (IsaWitness.Forms.Impl.Forms.SimdFpPair.pairRegister rt)
        (IsaWitness.Forms.Impl.Forms.SimdFpPair.pairRegister rt2)
        (IsaWitness.Forms.Impl.Forms.SimdFpPair.pairOffset .double imm) unknown)
      "{msg}").symm
  · exact (pairOverlapModel_eq_impl (IsaWitness.Forms.Impl.Forms.SimdFpPair.duplicates rt rt2)
      (fun unknown => frozenVectorPair {mode} .quad .MemOp_LOAD rn
        (IsaWitness.Forms.Impl.Forms.SimdFpPair.pairRegister rt)
        (IsaWitness.Forms.Impl.Forms.SimdFpPair.pairRegister rt2)
        (IsaWitness.Forms.Impl.Forms.SimdFpPair.pairOffset .quad imm) unknown)
      "{msg}").symm
  · rfl

theorem step : FormData.Step IsaWitness.Forms.Impl.Forms.SimdFpPair.{name}.data := by
  unfold FormData.Step
  simp only [IsaWitness.Forms.Impl.Forms.SimdFpPair.{name}.data, Bool.false_eq_true, ↓reduceIte]
  refine eodPairStep (m := model) rfl ?_ ?_
  · intro real _ x pc s ready
    rw [binding x real pc s ready]
    exact congrFun (decodeFields x) _
  · intro bti x s ready hb
    exact pairDecode_run {mode} x.rn x.rt x.rt2 x.imm x.opc bti s ready hb

end {name}
""")

    store_specs = [
        ("Stnp", ".nonTemporal", 602, "0x3FC00000#32", "0x2C000000#32", 5, 0, 46,
         "decode_stnp_fpsimd_aarch64_instrs_memory_pair_simdfp_no_alloc"),
        ("StpPost", ".postIndexed", 606, "0x3FC00000#32", "0x2C800000#32", 5, 4, 46,
         "decode_stp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx"),
        ("StpPre", ".preIndexed", 607, "0x3FC00000#32", "0x2D800000#32", 5, 5, 46,
         "decode_stp_fpsimd_aarch64_instrs_memory_pair_simdfp_pre_idx"),
        ("StpOffset", ".offset", 608, "0x3FC00000#32", "0x2D000000#32", 5, 6, 46,
         "decode_stp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset"),
    ]
    for name, mode, see, mask, val, seg, arm, arm_len, dec in store_specs:
        ft = f"IsaWitness.Forms.Impl.Forms.SimdFpPair.{name}.Fields"
        enc = f"IsaWitness.Forms.Impl.Forms.SimdFpPair.{name}.encode"
        out.append(f"""\
namespace {name}

private abbrev F := {ft}
private abbrev enc := {enc}

{FIELD_LEMMA.format(name="opc", enc_full=enc, lo=30, w=2, rhs="x.opc")}

{FIELD_LEMMA.format(name="l", enc_full=enc, lo=22, w=1, rhs="0#1")}

{FIELD_LEMMA.format(name="imm", enc_full=enc, lo=15, w=7, rhs="x.imm")}

{FIELD_LEMMA.format(name="rt2", enc_full=enc, lo=10, w=5, rhs="x.rt2")}

{FIELD_LEMMA.format(name="rn", enc_full=enc, lo=5, w=5, rhs="x.rn")}

{FIELD_LEMMA.format(name="rt", enc_full=enc, lo=0, w=5, rhs="x.rt")}

{MASK_LEMMA.format(enc_full=enc, mask=mask, val=val)}

{BINDING_TMPL.format(
    dec=dec,
    dec_args="x.rt x.rn x.rt2 x.imm 0#1 x.opc",
    see=see, mask=mask, val=val, seg=seg, arm=arm, arm_len=arm_len,
    slice_args=fmt_slice_args([(0, 5), (5, 5), (10, 5), (15, 7), (22, 1), (30, 2)]),
    field_lemmas="field_rt, field_rn, field_rt2, field_imm, field_l, field_opc"
)}

private def model (x : F) : ArmFull.SailM Unit :=
  match IsaWitness.Forms.Impl.Forms.SimdFpPair.pairSize x.opc with
  | none => Sail.ConcurrencyInterfaceV1.PreSail.sailThrow (.Error_Undefined ())
  | some size =>
      frozenVectorPair {mode} size .MemOp_STORE x.rn
        (IsaWitness.Forms.Impl.Forms.SimdFpPair.pairRegister x.rt)
        (IsaWitness.Forms.Impl.Forms.SimdFpPair.pairRegister x.rt2)
        (IsaWitness.Forms.Impl.Forms.SimdFpPair.pairOffset size x.imm) false

private theorem decodeFields (x : F) :
    Model.{dec} x.rt x.rn x.rt2 x.imm 0#1 x.opc =
      (do ArmFull.Functions.__ArmCertEndOfDecode (); model x : ArmFull.SailM Unit) := by
  rcases x with ⟨opc, imm, rt2, rn, rt⟩
  rcases bit2_cases opc with rfl | rfl | rfl | rfl <;>
    simp (config := {{decide := true}}) only [Model.{dec}, model,
      IsaWitness.Forms.Impl.Forms.SimdFpPair.pairSize,
      IsaWitness.Forms.Impl.Forms.SimdFpPair.pairOffset,
      IsaWitness.Forms.Impl.LdstKit.VectorPairSize.transfer,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.bits,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.bytes,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.scale,
      IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing.nonTemp,
      IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing.postIndex,
      IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing.writeback, frozenVectorPair, toIndex,
      tagRN, IsaWitness.Forms.Impl.Forms.SimdFpPair.pairRegister, Nat.reducePow, Nat.reduceMul,
      ArmFull.assert, Sail.ConcurrencyInterfaceV1.PreSail.assert, pure_bind, bind_assoc,
      Bool.not_false, Bool.false_eq_true, Bool.true_eq, Bool.true_and, Bool.false_and,
      Bool.false_or, Bool.true_or, ↓reduceIte] <;> rfl

theorem step : FormData.Step IsaWitness.Forms.Impl.Forms.SimdFpPair.{name}.data := by
  unfold FormData.Step
  simp only [IsaWitness.Forms.Impl.Forms.SimdFpPair.{name}.data, Bool.false_eq_true, ↓reduceIte]
  refine memBtiStep (m := model) rfl ?_ ?_
  · intro real _ x pc s ready
    rw [binding x real pc s ready]
    exact congrFun (decodeFields x) _
  · intro x s ready
    dsimp only [IsaWitness.Forms.Impl.Forms.SimdFpPair.{name}.exec]
    unfold model IsaWitness.Forms.Impl.Forms.SimdFpPair.{name}.program
    cases IsaWitness.Forms.Impl.Forms.SimdFpPair.pairSize x.opc
    · rw [hRun1.run_raise]; rfl
    · exact strVectorPair_run {mode} _ x.rn _ _ _ s ready

end {name}
""")

    out.append("end IsaWitness.ModelIface.Decode.FormsStep.SimdFpPairForms\n")
    return "\n".join(out)


def main():
    out_dir = sys.argv[1] if len(sys.argv) > 1 else "."
    os.makedirs(out_dir, exist_ok=True)
    files = {
        "SimdFpSingleForms.lean": emit_single_forms(),
        "SimdFpImmediateForms.lean": emit_immediate_forms(),
        "SimdFpPairForms.lean": emit_pair_forms(),
    }
    for fname, content in files.items():
        content = wrap_text(content)
        path = os.path.join(out_dir, fname)
        with open(path, "w") as f:
            f.write(content)
        long_lines = [(i + 1, len(l)) for i, l in enumerate(content.splitlines()) if len(l) > 100]
        print(f"wrote {path}: {len(content.splitlines())} lines, >100-col={len(long_lines)}")
        for ln, n in long_lines[:5]:
            print(f"  line {ln}: {n} cols")


if __name__ == "__main__":
    main()
