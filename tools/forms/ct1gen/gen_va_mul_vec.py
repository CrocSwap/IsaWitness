#!/usr/bin/env python3
"""D937/D969 mechanical porter for VectorArithMulVec (4 forms) + VectorArithMulLongVec (6 forms)."""
import sys, os
sys.path.insert(0, os.path.dirname(__file__))
from v10port import git_show, load_form_rows, strip_ns, mech_port_body, wrap_c6

form_rows = load_form_rows()

def port_va(path, ns):
    s = mech_port_body(strip_ns(git_show(path), ns))
    return (s
        .replace("IsaWitness.Std.Decode.singletonAccess", "IsaWitness.ModelIface.Decode.singletonAccess")
        .replace("v10RangeFoldRun ", "v10RangeFoldRunN ")
    )

mul_defs = port_va("IsaWitness/Std/Forms/VectorArithmetic/Multiply/Defs.lean", "namespace IsaWitness.Std.Forms.VectorArithmetic.Multiply")
mul_prog = port_va("IsaWitness/Std/Forms/VectorArithmetic/Multiply.lean", "namespace IsaWitness.Std.Forms.VectorArithmetic.Multiply")
ma_defs  = port_va("IsaWitness/Std/Forms/VectorArithmetic/MultiplyAccumulate/Defs.lean", "namespace IsaWitness.Std.Forms.VectorArithmetic.MultiplyAccumulate")
ma_prog  = port_va("IsaWitness/Std/Forms/VectorArithmetic/MultiplyAccumulate.lean", "namespace IsaWitness.Std.Forms.VectorArithmetic.MultiplyAccumulate")

mlv_defs = port_va("IsaWitness/Std/Forms/VectorArithmetic/MultiplyLongVector/Defs.lean", "namespace IsaWitness.Std.Forms.VectorArithmetic.MultiplyLongVector")
mlv_prog = port_va("IsaWitness/Std/Forms/VectorArithmetic/MultiplyLongVector.lean", "namespace IsaWitness.Std.Forms.VectorArithmetic.MultiplyLongVector")
mlav_defs = port_va("IsaWitness/Std/Forms/VectorArithmetic/MultiplyLongAccumulateVector/Defs.lean", "namespace IsaWitness.Std.Forms.VectorArithmetic.MultiplyLongAccumulateVector")
mlav_prog = port_va("IsaWitness/Std/Forms/VectorArithmetic/MultiplyLongAccumulateVector.lean", "namespace IsaWitness.Std.Forms.VectorArithmetic.MultiplyLongAccumulateVector")

# 1. VectorArithMulVec.lean (4 forms: Mul, Pmul, Mla, Mls)
mul_forms = []
for thm, ctor, arm, prog_fn, model_fn, b29, extra_simp in [
    ("step_mul_vec", "mul_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product", 31,
     "mulProg", "mulModelFor", "0#1", "mulModelFor, mulLayout, Multiply.model"),
    ("step_pmul", "pmul_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product", 32,
     "pmulProg", "pmulModelFor", "1#1", "pmulModelFor, pmulLayout, Multiply.model"),
    ("step_mla_vec", "mla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum", 27,
     "mlaProg false", "mlaModelFor false", "0#1", "mlaModelFor, mulLayout, MultiplyAccumulate.model"),
    ("step_mls_vec", "mls_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum", 28,
     "mlaProg true", "mlaModelFor true", "1#1", "mlaModelFor, mulLayout, MultiplyAccumulate.model"),
]:
    mask, val, see = form_rows[ctor]
    dec_fn = f"decode_{ctor}"
    run_thm = prog_fn.split()[0].replace("Prog", "ModelFor_run")
    run_args = "false " if "false" in prog_fn else ("true " if "true" in prog_fn else "")
    mul_forms.append(f"""theorem {thm} {{real : Type}} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.{ctor} s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.{ctor}
      = Form.value
      Form.{ctor})
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.{ctor})
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          ({prog_fn} size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep (m := {model_fn} size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
    ready hbti ?_ ({run_thm} ready {run_args}size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 8 < segs.length := by change 8 < 16; decide
  let arm := segs[8].get ⟨{arm}, by change {arm} < 42; decide⟩
  have hp : word &&& {mask} = {val} := pinned
  have hroute := decodeCertified (real := real) pc s 8 hseg none {see} arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = {b29} := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change {dec_fn}
    (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := {{ decide := true }}) only [
      {dec_fn},
      {extra_simp}, Layout.fromEncoding, Layout.bits, Layout.lanes,
      Shape.bits, Shape.lanes, dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
""")

mul_mod = wrap_c6(f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduce
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorArithmetic` MUL/PMUL/MLA/MLS vector (4 forms; ported D937 / D969)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduce
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithMulVec

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]

private theorem dataSize_legal (wide : Bool) : SimdReg.Width (dataSize wide) := by
  cases wide
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

namespace Multiply
{mul_defs}
{mul_prog}
end Multiply

namespace MultiplyAccumulate
{ma_defs}
{ma_prog}
end MultiplyAccumulate

def mulLayout (wide : Bool) (size : BitVec 2) : Option (Layout wide) :=
  if size == 3#2 then none else Layout.fromEncoding size wide

def pmulLayout (wide : Bool) (size : BitVec 2) : Option (Layout wide) :=
  if size == 0#2 then some (.byte wide) else none

def mulProg (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) : Prog :=
  match mulLayout (q == 1#1) size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l => VectorResult.prog [4664, 4665, 4666, 4667] d (Multiply.value (.vector l) (.integer l.bits) n m)

def pmulProg (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) : Prog :=
  if size == 0#2 then
    VectorResult.prog [4664, 4665, 4666, 4667] d (Multiply.value (.vector (.byte (q == 1#1))) .polynomial n m)
  else .raise (fun _ => .Error_Undefined ())

def mlaProg (sub : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) : Prog :=
  match mulLayout (q == 1#1) size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l => VectorResult.prog [4647, 4648, 4649, 4650] d (MultiplyAccumulate.value (.vector l) sub d n m)

private noncomputable def mulModelFor (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) : SailM Unit :=
  match mulLayout (q == 1#1) size with
  | none => sailThrow (.Error_Undefined ())
  | some l => Multiply.model (.vector l) (.integer l.bits) d n m

private noncomputable def pmulModelFor (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) : SailM Unit :=
  if size == 0#2 then Multiply.model (.vector (.byte (q == 1#1))) .polynomial d n m
  else sailThrow (.Error_Undefined ())

private noncomputable def mlaModelFor (sub : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) : SailM Unit :=
  match mulLayout (q == 1#1) size with
  | none => sailThrow (.Error_Undefined ())
  | some l => MultiplyAccumulate.model (.vector l) sub d n m

private theorem mulModelFor_run {{form : Form}} {{s : State}} (ready : UserReady form s)
    (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    mulModelFor size q d n m
      (BtiStep.bumpsState [] {{ s with regs := Register.SEE.set form.seeIndex s.regs }}) =
    (mulProg size q d n m).run
      (BtiStep.bumpsState [] {{ s with regs := Register.SEE.set form.seeIndex s.regs }}) := by
  cases h : mulLayout (q == 1#1) size with
  | none => simp only [mulModelFor, mulProg, h]; rfl
  | some l =>
    simp only [mulModelFor, mulProg, h]
    exact hVR.result_run (dataSize_legal (q == 1#1)) (Multiply.model_run (.vector l) (.integer l.bits) d n m) _
      (hRdy.preparedConfig ready form.seeIndex [])

private theorem pmulModelFor_run {{form : Form}} {{s : State}} (ready : UserReady form s)
    (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    pmulModelFor size q d n m
      (BtiStep.bumpsState [] {{ s with regs := Register.SEE.set form.seeIndex s.regs }}) =
    (pmulProg size q d n m).run
      (BtiStep.bumpsState [] {{ s with regs := Register.SEE.set form.seeIndex s.regs }}) := by
  by_cases h : (size == 0#2) = true
  · simp only [pmulModelFor, pmulProg, h, ↓reduceIte]
    exact hVR.result_run (dataSize_legal (q == 1#1)) (Multiply.model_run (.vector (.byte (q == 1#1))) .polynomial d n m) _
      (hRdy.preparedConfig ready form.seeIndex [])
  · simp only [pmulModelFor, pmulProg, h, ↓reduceIte]; rfl

private theorem mlaModelFor_run {{form : Form}} {{s : State}} (ready : UserReady form s)
    (sub : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    mlaModelFor sub size q d n m
      (BtiStep.bumpsState [] {{ s with regs := Register.SEE.set form.seeIndex s.regs }}) =
    (mlaProg sub size q d n m).run
      (BtiStep.bumpsState [] {{ s with regs := Register.SEE.set form.seeIndex s.regs }}) := by
  cases h : mulLayout (q == 1#1) size with
  | none => simp only [mlaModelFor, mlaProg, h]; rfl
  | some l =>
    simp only [mlaModelFor, mlaProg, h]
    exact hVR.result_run (dataSize_legal (q == 1#1))
      (MultiplyAccumulate.model_run (.vector l) sub d n m) _
      (hRdy.preparedConfig ready form.seeIndex [])

private theorem sizes (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  have upper : x.toNat < 4 := x.isLt
  have vals : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 := by omega
  rcases vals with h | h | h | h <;>
    · have hx : x = BitVec.ofNat 2 x.toNat := by simp
      rw [hx, h]; decide

private theorem widths (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  have upper : x.toNat < 2 := x.isLt
  have vals : x.toNat = 0 ∨ x.toNat = 1 := by omega
  rcases vals with h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (BitVec.eq_of_toNat_eq h)

{"".join(mul_forms)}

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithMulVec
""")
open("IsaWitness/ModelIface/Decode/FormsStep/VectorArithMulVec.lean", "w").write(mul_mod)

# 2. VectorArithMulLongVec.lean (6 forms: Smull, Umull, Smlal, Smlsl, Umlal, Umlsl)
mlong_forms = []
for thm, ctor, arm, uns, b29 in [
    ("step_smull_vec", "smull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product", 16, "false", "0#1"),
    ("step_umull_vec", "umull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product", 17, "true", "1#1"),
]:
    mask, val, see = form_rows[ctor]
    dec_fn = f"decode_{ctor}"
    mlong_forms.append(f"""theorem {thm} {{real : Type}} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.{ctor} s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.{ctor}
      = Form.value
      Form.{ctor})
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.{ctor})
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (mullProg {uns} size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep (m := mullModelFor {uns} size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
    ready hbti ?_ (mullModelFor_run ready {uns} size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 11 < segs.length := by change 11 < 16; decide
  let arm := segs[11].get ⟨{arm}, by change {arm} < 34; decide⟩
  have hp : word &&& {mask} = {val} := pinned
  have hroute := decodeCertified (real := real) pc s 11 hseg none {see} arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = {b29} := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change {dec_fn}
    (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := {{ decide := true }}) only [
      {dec_fn},
      mullModelFor, MultiplyLongVector.model, wideningLayout, Layout.fromEncoding, Layout.bits,
      Layout.lanes, dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
""")

for thm, ctor, arm, sub, uns, b13, b29 in [
    ("step_smlal_vec", "smlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum", 4, "false", "false", "0#1", "0#1"),
    ("step_smlsl_vec", "smlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum", 5, "true", "false", "1#1", "0#1"),
    ("step_umlal_vec", "umlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum", 6, "false", "true", "0#1", "1#1"),
    ("step_umlsl_vec", "umlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum", 7, "true", "true", "1#1", "1#1"),
]:
    mask, val, see = form_rows[ctor]
    dec_fn = f"decode_{ctor}"
    mlong_forms.append(f"""theorem {thm} {{real : Type}} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.{ctor} s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.{ctor}
      = Form.value
      Form.{ctor})
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.{ctor})
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (mlalProg {sub} {uns} size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep (m := mlalModelFor {sub} {uns} size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
    ready hbti ?_ (mlalModelFor_run ready {sub} {uns} size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 11 < segs.length := by change 11 < 16; decide
  let arm := segs[11].get ⟨{arm}, by change {arm} < 34; decide⟩
  have hp : word &&& {mask} = {val} := pinned
  have hroute := decodeCertified (real := real) pc s 11 hseg none {see} arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 13 1 = {b13} := sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = {b29} := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change {dec_fn}
    (fld word 0 5) (fld word 5 5) (fld word 13 1) (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := {{ decide := true }}) only [
      {dec_fn},
      mlalModelFor, MultiplyLongAccumulateVector.model, wideningLayout, Layout.fromEncoding, Layout.bits,
      Layout.lanes, dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
""")

mlong_mod = wrap_c6(f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduce
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithResize
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorArithmetic` SMULL/UMULL/SMLAL/SMLSL/UMLAL/UMLSL vector (6 forms; D937 / D969)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduce
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithResize
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithMulLongVec

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]

private theorem dataSize_legal (wide : Bool) : SimdReg.Width (dataSize wide) := by
  cases wide
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

namespace MultiplyLongVector
{mlv_defs}
{mlv_prog}
end MultiplyLongVector

namespace MultiplyLongAccumulateVector
{mlav_defs}
{mlav_prog}
end MultiplyLongAccumulateVector

def wideningLayout (wide : Bool) (size : BitVec 2) : Option (Layout wide) :=
  if size == 3#2 then none else Layout.fromEncoding size wide

def mullProg (uns : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) : Prog :=
  match wideningLayout false size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l => VectorResult.prog [4852, 4853, 4854] d (MultiplyLongVector.value l uns (q == 1#1) n m)

def mlalProg (sub uns : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) : Prog :=
  match wideningLayout false size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l => VectorResult.prog [4830, 4831, 4832, 4833, 4834] d
      (MultiplyLongAccumulateVector.value l sub uns (q == 1#1) d n m)

private noncomputable def mullModelFor (uns : Bool) (size : BitVec 2) (q : BitVec 1)
    (d n m : Fin 32) : SailM Unit :=
  match wideningLayout false size with
  | none => sailThrow (.Error_Undefined ())
  | some l => MultiplyLongVector.model l uns (q == 1#1) d n m

private noncomputable def mlalModelFor (sub uns : Bool) (size : BitVec 2) (q : BitVec 1)
    (d n m : Fin 32) : SailM Unit :=
  match wideningLayout false size with
  | none => sailThrow (.Error_Undefined ())
  | some l => MultiplyLongAccumulateVector.model l sub uns (q == 1#1) d n m

private theorem mullModelFor_run {{form : Form}} {{s : State}} (ready : UserReady form s)
    (uns : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    mullModelFor uns size q d n m
      (BtiStep.bumpsState [] {{ s with regs := Register.SEE.set form.seeIndex s.regs }}) =
    (mullProg uns size q d n m).run
      (BtiStep.bumpsState [] {{ s with regs := Register.SEE.set form.seeIndex s.regs }}) := by
  cases h : wideningLayout false size with
  | none => simp only [mullModelFor, mullProg, h]; rfl
  | some l =>
    simp only [mullModelFor, mullProg, h]
    exact hVR.result_run (dataSize_legal true)
      (MultiplyLongVector.model_run l uns (q == 1#1) d n m) _
      (hRdy.preparedConfig ready form.seeIndex [])

private theorem mlalModelFor_run {{form : Form}} {{s : State}} (ready : UserReady form s)
    (sub uns : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    mlalModelFor sub uns size q d n m
      (BtiStep.bumpsState [] {{ s with regs := Register.SEE.set form.seeIndex s.regs }}) =
    (mlalProg sub uns size q d n m).run
      (BtiStep.bumpsState [] {{ s with regs := Register.SEE.set form.seeIndex s.regs }}) := by
  cases h : wideningLayout false size with
  | none => simp only [mlalModelFor, mlalProg, h]; rfl
  | some l =>
    simp only [mlalModelFor, mlalProg, h]
    exact hVR.result_run (dataSize_legal true)
      (MultiplyLongAccumulateVector.model_run l sub uns (q == 1#1) d n m) _
      (hRdy.preparedConfig ready form.seeIndex [])

private theorem sizes (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  have upper : x.toNat < 4 := x.isLt
  have vals : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 := by omega
  rcases vals with h | h | h | h <;>
    · have hx : x = BitVec.ofNat 2 x.toNat := by simp
      rw [hx, h]; decide

private theorem widths (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  have upper : x.toNat < 2 := x.isLt
  have vals : x.toNat = 0 ∨ x.toNat = 1 := by omega
  rcases vals with h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (BitVec.eq_of_toNat_eq h)

{"".join(mlong_forms)}

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithMulLongVec
""")
open("IsaWitness/ModelIface/Decode/FormsStep/VectorArithMulLongVec.lean", "w").write(mlong_mod)
print("Generated VectorArithMulVec (4 forms) and VectorArithMulLongVec (6 forms)")
