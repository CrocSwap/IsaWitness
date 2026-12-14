#!/usr/bin/env python3
"""D937/D969 mechanical porter for VectorArithMulElt (3 forms) + VectorArithMulLongElt (6 forms)."""
import sys, os
sys.path.insert(0, os.path.dirname(__file__))
from v10port import git_show, load_form_rows, strip_ns, mech_port_body, wrap_c6

form_rows = load_form_rows()

def port_va(path, ns):
    s = mech_port_body(strip_ns(git_show(path), ns))
    return (s
        .replace("IsaWitness.Std.Decode.singletonAccess", "IsaWitness.ModelIface.Decode.singletonAccess")
        .replace("IsaWitness.Std.Regime.bit1_cases", "bit1_cases")
        .replace("IsaWitness.Std.Regime.bit2_cases", "bit2_cases")
        .replace("v10RangeFoldRun ", "v10RangeFoldRunN ")
    )

ima_defs = port_va("IsaWitness/Std/Forms/VectorArithmetic/IndexedMultiplyAccumulate/Defs.lean",
                   "namespace IsaWitness.Std.Forms.VectorArithmetic.IndexedMultiplyAccumulate")
ima_prog = port_va("IsaWitness/Std/Forms/VectorArithmetic/IndexedMultiplyAccumulate.lean",
                   "namespace IsaWitness.Std.Forms.VectorArithmetic.IndexedMultiplyAccumulate")
im_defs  = port_va("IsaWitness/Std/Forms/VectorArithmetic/IndexedMultiply/Defs.lean",
                   "namespace IsaWitness.Std.Forms.VectorArithmetic.IndexedMultiply")
im_prog  = port_va("IsaWitness/Std/Forms/VectorArithmetic/IndexedMultiply.lean",
                   "namespace IsaWitness.Std.Forms.VectorArithmetic.IndexedMultiply")
iml_defs = port_va("IsaWitness/Std/Forms/VectorArithmetic/IndexedMultiplyLong/Defs.lean",
                   "namespace IsaWitness.Std.Forms.VectorArithmetic.IndexedMultiplyLong")
iml_prog = port_va("IsaWitness/Std/Forms/VectorArithmetic/IndexedMultiplyLong.lean",
                   "namespace IsaWitness.Std.Forms.VectorArithmetic.IndexedMultiplyLong")

HELPERS = """theorem bit2_cases (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  have upper : x.toNat < 4 := x.isLt
  have vals : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 := by omega
  rcases vals with h | h | h | h <;>
    · have hx : x = BitVec.ofNat 2 x.toNat := by simp
      rw [hx, h]; decide

theorem bit1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  have upper : x.toNat < 2 := x.isLt
  have vals : x.toNat = 0 ∨ x.toNat = 1 := by omega
  rcases vals with h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (BitVec.eq_of_toNat_eq h)

theorem dataSize_legal (wide : Bool) : SimdReg.Width (dataSize wide) := by
  cases wide
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
"""

# 1. VectorArithMulEltKernel.lean
kern_mod = wrap_c6(f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduce
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithResize
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithMulLongVec
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves

/-!
# `FormsStep` kernel for `VectorArithmetic` indexed multiply (9 forms; ported D937 / D969)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduce
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithResize
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithMulLongVec
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithMulEltKernel

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]

{HELPERS}

namespace IndexedMultiplyAccumulate
{ima_defs}
{ima_prog}
end IndexedMultiplyAccumulate

open IndexedMultiplyAccumulate

namespace IndexedMultiply
{im_defs}
{im_prog}
end IndexedMultiply

namespace IndexedMultiplyLong
{iml_defs}
{iml_prog}
end IndexedMultiplyLong

def draws (mode : Option Bool) : List Nat :=
  [(IndexedMultiplyLong.sites mode).1, (IndexedMultiplyLong.sites mode).2.1,
   (IndexedMultiplyLong.sites mode).2.2]

def mulEltProg (size : BitVec 2) (q h l m : BitVec 1) (rm : BitVec 4) (d n : Fin 32) : Prog :=
  match IndexedMultiplyAccumulate.select (q == 1#1) size h l m rm with
  | none => .raise (fun _ => .Error_Undefined ())
  | some c => VectorResult.prog [4668, 4669, 4670] d (IndexedMultiply.value (.vector c.layout) c.source n)

def mlaEltProg (sub : Bool) (size : BitVec 2) (q h l m : BitVec 1) (rm : BitVec 4) (d n : Fin 32) : Prog :=
  match IndexedMultiplyAccumulate.select (q == 1#1) size h l m rm with
  | none => .raise (fun _ => .Error_Undefined ())
  | some c => VectorResult.prog [4651, 4652, 4653] d (IndexedMultiplyAccumulate.value (.vector c.layout) c.source sub d n)

def mlongEltProg (mode : Option Bool) (uns : Bool) (size : BitVec 2) (q h l m : BitVec 1)
    (rm : BitVec 4) (d n : Fin 32) : Prog :=
  match IndexedMultiplyAccumulate.select false size h l m rm with
  | none => .raise (fun _ => .Error_Undefined ())
  | some c => VectorResult.prog (draws mode) d
      (IndexedMultiplyLong.value c.layout c.source mode uns (q == 1#1) d n)

noncomputable def mulEltModelFor (size : BitVec 2) (q h l m : BitVec 1) (rm : BitVec 4)
    (d n : Fin 32) : SailM Unit :=
  match IndexedMultiplyAccumulate.select (q == 1#1) size h l m rm with
  | none => sailThrow (.Error_Undefined ())
  | some c => IndexedMultiply.model (.vector c.layout) c.source d n

noncomputable def mlaEltModelFor (sub : Bool) (size : BitVec 2) (q h l m : BitVec 1)
    (rm : BitVec 4) (d n : Fin 32) : SailM Unit :=
  match IndexedMultiplyAccumulate.select (q == 1#1) size h l m rm with
  | none => sailThrow (.Error_Undefined ())
  | some c => IndexedMultiplyAccumulate.model (.vector c.layout) c.source sub d n

noncomputable def mlongEltModelFor (mode : Option Bool) (uns : Bool) (size : BitVec 2)
    (q h l m : BitVec 1) (rm : BitVec 4) (d n : Fin 32) : SailM Unit :=
  match IndexedMultiplyAccumulate.select false size h l m rm with
  | none => sailThrow (.Error_Undefined ())
  | some c => IndexedMultiplyLong.model c.layout c.source mode uns (q == 1#1) d n

theorem mulEltModelFor_run {{form : Form}} {{s : State}} (ready : UserReady form s)
    (pre : List Nat) (size : BitVec 2) (q h l m : BitVec 1) (rm : BitVec 4) (d n : Fin 32) :
    mulEltModelFor size q h l m rm d n
      (BtiStep.bumpsState pre {{ s with regs := Register.SEE.set form.seeIndex s.regs }}) =
    (mulEltProg size q h l m rm d n).run
      (BtiStep.bumpsState pre {{ s with regs := Register.SEE.set form.seeIndex s.regs }}) := by
  cases hs : IndexedMultiplyAccumulate.select (q == 1#1) size h l m rm with
  | none => simp only [mulEltModelFor, mulEltProg, hs]; rfl
  | some c =>
    simp only [mulEltModelFor, mulEltProg, hs]
    exact hVR.result_run (dataSize_legal (q == 1#1))
      (IndexedMultiply.model_run (.vector c.layout) c.source d n) _
      (hRdy.preparedConfig ready form.seeIndex pre)

theorem mlaEltModelFor_run {{form : Form}} {{s : State}} (ready : UserReady form s)
    (pre : List Nat) (sub : Bool) (size : BitVec 2) (q h l m : BitVec 1) (rm : BitVec 4)
    (d n : Fin 32) :
    mlaEltModelFor sub size q h l m rm d n
      (BtiStep.bumpsState pre {{ s with regs := Register.SEE.set form.seeIndex s.regs }}) =
    (mlaEltProg sub size q h l m rm d n).run
      (BtiStep.bumpsState pre {{ s with regs := Register.SEE.set form.seeIndex s.regs }}) := by
  cases hs : IndexedMultiplyAccumulate.select (q == 1#1) size h l m rm with
  | none => simp only [mlaEltModelFor, mlaEltProg, hs]; rfl
  | some c =>
    simp only [mlaEltModelFor, mlaEltProg, hs]
    exact hVR.result_run (dataSize_legal (q == 1#1))
      (IndexedMultiplyAccumulate.model_run (.vector c.layout) c.source sub d n) _
      (hRdy.preparedConfig ready form.seeIndex pre)

theorem mlongEltModelFor_run {{form : Form}} {{s : State}} (ready : UserReady form s)
    (pre : List Nat) (mode : Option Bool) (uns : Bool) (size : BitVec 2)
    (q h l m : BitVec 1) (rm : BitVec 4) (d n : Fin 32) :
    mlongEltModelFor mode uns size q h l m rm d n
      (BtiStep.bumpsState pre {{ s with regs := Register.SEE.set form.seeIndex s.regs }}) =
    (mlongEltProg mode uns size q h l m rm d n).run
      (BtiStep.bumpsState pre {{ s with regs := Register.SEE.set form.seeIndex s.regs }}) := by
  cases hs : IndexedMultiplyAccumulate.select false size h l m rm with
  | none => simp only [mlongEltModelFor, mlongEltProg, hs]; rfl
  | some c =>
    simp only [mlongEltModelFor, mlongEltProg, hs]
    exact hVR.result_run (dataSize_legal true)
      (IndexedMultiplyLong.model_run c.layout c.source mode uns (q == 1#1) d n) _
      (hRdy.preparedConfig ready form.seeIndex pre)

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithMulEltKernel
""")
open("IsaWitness/ModelIface/Decode/FormsStep/VectorArithMulEltKernel.lean", "w").write(kern_mod)

def mk_elt_thm(thm, ctor, seg, seg_len, arm, pre_sites, prog_fn, model_fn, run_fn, run_extra, has_op, op_bit, has_u, u_bit, extra_simp):
    mask, val, see = form_rows[ctor]
    dec_fn = f"decode_{ctor}"
    pa, pb = [x.strip() for x in pre_sites.strip("[]").split(",")]
    hyps = ""
    if has_op:
        hyps += f"  have hop : fld word 14 1 = {op_bit} := sliceOfMask (lo := 14) (len := 1) hp (by decide)\n"
    if has_u:
        hyps += f"  have hu : fld word 29 1 = {u_bit} := sliceOfMask (lo := 29) (len := 1) hp (by decide)\n"
    flds = ["(fld word 0 5)", "(fld word 5 5)", "(fld word 11 1)"]
    rws = ["hrd", "hrn", "hh"]
    if has_op:
        flds.append("(fld word 14 1)"); rws.append("hop")
    flds += ["(fld word 16 4)", "(fld word 20 1)", "(fld word 21 1)", "(fld word 22 2)"]
    rws += ["hrm", "hm", "hl", "hsz"]
    if has_u:
        flds.append("(fld word 29 1)"); rws.append("hu")
    flds.append("(fld word 30 1)"); rws.append("hq")
    return f"""theorem {thm} {{real : Type}} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (l m : BitVec 1) (rm : BitVec 4)
    (h : BitVec 1) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.{ctor} s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.{ctor}
      = Form.value
      Form.{ctor})
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hl : fld word 21 1 = l) (hm : fld word 20 1 = m)
    (hrm : fld word 16 4 = rm) (hh : fld word 11 1 = h)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.{ctor})
        r) [.bInt .SEE]
        (BtiStep.bumps {pre_sites} (EodCases.eodW bti
          ({prog_fn} size q h l m rm ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep (preSites := {pre_sites})
    (m := {model_fn} size q h l m rm ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
    ready hbti ?_ ({run_fn} ready {pre_sites} {run_extra}size q h l m rm ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : {seg} < segs.length := by change {seg} < 16; decide
  let arm := segs[{seg}].get ⟨{arm}, by change {arm} < {seg_len}; decide⟩
  have hp : word &&& {mask} = {val} := pinned
  have hroute := decodeCertified (real := real) pc s {seg} hseg none {see} arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
{hyps}  change {dec_fn}
    {" ".join(flds)}
    {{ s with regs := Register.SEE.set {see} s.regs }} = _
  rw [{", ".join(rws)}]
  have nat (r : Nat) : Sail.Int.toNatChecked (r : Int) = r := by simp
  have hsee : Form.seeIndex
      Form.{ctor} = {see} := rfl
  rw [hsee]
  generalize {{ s with regs := Register.SEE.set {see} s.regs }} = t
  have s0 : (0#2).toNat = 0 := rfl
  have s1 : (1#2).toNat = 1 := rfl
  have s2 : (2#2).toNat = 2 := rfl
  have s3 : (3#2).toNat = 3 := rfl
  have idxWidth (hb : BitVec 1) :
      Sail.Int.toNatChecked (if hb == 1#1 then 128 else 64) = dataSize (hb == 1#1) := by
    rcases bit1_cases hb with rfl | rfl <;> rfl
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    (simp (config := {{ decide := true }}) only [
      {dec_fn},
      {extra_simp}, IndexedMultiplyAccumulate.select, hsee, s0, s1, s2, s3, idxWidth,
      Shape.bits, Shape.lanes, Layout.bits, Layout.lanes, Layout.pairs, dataSize,
      BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind,
      Pure.pure, EStateM.pure, Functor.map, EStateM.map, occLabel_run, PreSail.undefined_range_at,
      PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
      EStateM.get, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil];
     first | rfl | (cases __ArmCertEndOfDecode () (bumpState {pb} (bumpState {pa} t)) <;> rfl))
"""

def write_form_mod(mod_name, doc, body):
    txt = wrap_c6(f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithMulEltKernel
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorArithmetic` {doc} (ported D937 / D969)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithMulEltKernel
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.{mod_name}

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]

{body}

end IsaWitness.ModelIface.Decode.FormsStep.{mod_name}
""")
    open(f"IsaWitness/ModelIface/Decode/FormsStep/{mod_name}.lean", "w").write(txt)

write_form_mod("VectorArithMulElt", "MUL/MLA/MLS element (3 forms)", "".join([
    mk_elt_thm("step_mul_elt", "mul_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_int", 8, 42, 33,
               "[4671, 4672]", "mulEltProg", "mulEltModelFor", "mulEltModelFor_run", "", False, None, False, None,
               "mulEltModelFor, IndexedMultiply.model"),
    mk_elt_thm("step_mla_elt", "mla_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int", 8, 42, 29,
               "[4654, 4655]", "mlaEltProg false", "mlaEltModelFor false", "mlaEltModelFor_run", "false ", True, "0#1", False, None,
               "mlaEltModelFor, IndexedMultiplyAccumulate.model"),
    mk_elt_thm("step_mls_elt", "mls_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int", 8, 42, 30,
               "[4656, 4657]", "mlaEltProg true", "mlaEltModelFor true", "mlaEltModelFor_run", "true ", True, "1#1", False, None,
               "mlaEltModelFor, IndexedMultiplyAccumulate.model"),
]))

write_form_mod("VectorArithMulLongElt1", "SMULL/UMULL element (2 forms)", "".join([
    mk_elt_thm("step_smull_elt", "smull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long", 11, 34, 18,
               "[4858, 4859]", "mlongEltProg none false", "mlongEltModelFor none false", "mlongEltModelFor_run", "none false ", False, None, True, "0#1",
               "mlongEltModelFor, IndexedMultiplyLong.model, IndexedMultiplyLong.sites"),
    mk_elt_thm("step_umull_elt", "umull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long", 11, 34, 19,
               "[4860, 4861]", "mlongEltProg none true", "mlongEltModelFor none true", "mlongEltModelFor_run", "none true ", False, None, True, "1#1",
               "mlongEltModelFor, IndexedMultiplyLong.model, IndexedMultiplyLong.sites"),
]))

write_form_mod("VectorArithMulLongElt2", "SMLAL/SMLSL/UMLAL/UMLSL element (4 forms)", "".join([
    mk_elt_thm("step_smlal_elt", "smlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long", 11, 34, 8,
               "[4838, 4839]", "mlongEltProg (some false) false", "mlongEltModelFor (some false) false", "mlongEltModelFor_run", "(some false) false ", True, "0#1", True, "0#1",
               "mlongEltModelFor, IndexedMultiplyLong.model, IndexedMultiplyLong.sites"),
    mk_elt_thm("step_smlsl_elt", "smlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long", 11, 34, 9,
               "[4840, 4841]", "mlongEltProg (some true) false", "mlongEltModelFor (some true) false", "mlongEltModelFor_run", "(some true) false ", True, "1#1", True, "0#1",
               "mlongEltModelFor, IndexedMultiplyLong.model, IndexedMultiplyLong.sites"),
    mk_elt_thm("step_umlal_elt", "umlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long", 11, 34, 10,
               "[4842, 4843]", "mlongEltProg (some false) true", "mlongEltModelFor (some false) true", "mlongEltModelFor_run", "(some false) true ", True, "0#1", True, "1#1",
               "mlongEltModelFor, IndexedMultiplyLong.model, IndexedMultiplyLong.sites"),
    mk_elt_thm("step_umlsl_elt", "umlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long", 11, 34, 11,
               "[4844, 4845]", "mlongEltProg (some true) true", "mlongEltModelFor (some true) true", "mlongEltModelFor_run", "(some true) true ", True, "1#1", True, "1#1",
               "mlongEltModelFor, IndexedMultiplyLong.model, IndexedMultiplyLong.sites"),
]))
print("Generated VectorArithMulEltKernel + VectorArithMulElt (3) + VectorArithMulLongElt1 (2) + VectorArithMulLongElt2 (4)")
