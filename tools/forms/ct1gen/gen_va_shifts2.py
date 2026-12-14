#!/usr/bin/env python3
"""D937/D969 mechanical porter for 10 immediate shift forms:
  - VectorArithShiftLeftKernel (ShiftLeft, ShiftLeftScalar, ShiftInsert, RightNarrow)
  - VectorArithShiftLeft (6 forms: Shl/Sli/Sri scalar + vector)
  - VectorArithShiftNarrowLong (4 forms: Shrn, Rshrn, Sshll, Ushll)
"""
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
        .replace(".positive", ".width_pos")
        .replace("l.pack_overwrites", "shape_fold_packed l")
        .replace("pure, fold_packed]", "pure]\n  exact congrArg (fun v => EStateM.Result.ok v s) (shape_fold_packed (.vector l) _ result)")
    )

sl_defs  = port_va("IsaWitness/Std/Forms/VectorArithmetic/ShiftLeft/Defs.lean", "namespace IsaWitness.Std.Forms.VectorArithmetic.ShiftLeft")
sl_prog  = port_va("IsaWitness/Std/Forms/VectorArithmetic/ShiftLeft.lean", "namespace IsaWitness.Std.Forms.VectorArithmetic.ShiftLeft")
sls_defs = port_va("IsaWitness/Std/Forms/VectorArithmetic/ShiftLeftScalar/Defs.lean", "namespace IsaWitness.Std.Forms.VectorArithmetic.ShiftLeftScalar")
sls_prog = port_va("IsaWitness/Std/Forms/VectorArithmetic/ShiftLeftScalar.lean", "namespace IsaWitness.Std.Forms.VectorArithmetic.ShiftLeftScalar")
si_defs  = port_va("IsaWitness/Std/Forms/VectorArithmetic/ShiftInsert/Defs.lean", "namespace IsaWitness.Std.Forms.VectorArithmetic.ShiftInsert")
si_prog  = port_va("IsaWitness/Std/Forms/VectorArithmetic/ShiftInsert.lean", "namespace IsaWitness.Std.Forms.VectorArithmetic.ShiftInsert")
rn_defs  = port_va("IsaWitness/Std/Forms/VectorArithmetic/RightNarrow/Defs.lean", "namespace IsaWitness.Std.Forms.VectorArithmetic")
rn_prog  = port_va("IsaWitness/Std/Forms/VectorArithmetic/RightNarrow.lean", "namespace IsaWitness.Std.Forms.VectorArithmetic")

# 1. VectorArithShiftLeftKernel.lean
kern_mod = wrap_c6(f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduce
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithResize
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftRightKernel
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves

/-!
# `FormsStep` kernel for `VectorArithmetic` SHL/SLI/SRI/SHRN/RSHRN/SSHLL/USHLL (10 forms; D937 / D969)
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
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftRightKernel
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftLeftKernel

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]

theorem dataSize_legal (wide : Bool) : SimdReg.Width (dataSize wide) := by
  cases wide
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem widths (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  have upper : x.toNat < 2 := x.isLt
  have vals : x.toNat = 0 ∨ x.toNat = 1 := by omega
  rcases vals with h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (BitVec.eq_of_toNat_eq h)

theorem immh_cases (x : BitVec 4) :
    x = 0#4 ∨ x = 1#4 ∨ x = 2#4 ∨ x = 3#4 ∨ x = 4#4 ∨ x = 5#4 ∨ x = 6#4 ∨ x = 7#4 ∨
    x = 8#4 ∨ x = 9#4 ∨ x = 10#4 ∨ x = 11#4 ∨ x = 12#4 ∨ x = 13#4 ∨ x = 14#4 ∨ x = 15#4 := by
  have upper : x.toNat < 16 := x.isLt
  have vals : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 ∨
      x.toNat = 4 ∨ x.toNat = 5 ∨ x.toNat = 6 ∨ x.toNat = 7 ∨
      x.toNat = 8 ∨ x.toNat = 9 ∨ x.toNat = 10 ∨ x.toNat = 11 ∨
      x.toNat = 12 ∨ x.toNat = 13 ∨ x.toNat = 14 ∨ x.toNat = 15 := by omega
  rcases vals with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    · have hx : x = BitVec.ofNat 4 x.toNat := by simp
      rw [hx, h]; decide

theorem width1 : _shl_int_general 8 (HighestSetBit (1#4)) = 8 := by decide +kernel
theorem width2 : _shl_int_general 8 (HighestSetBit (2#4)) = 16 := by decide +kernel
theorem width3 : _shl_int_general 8 (HighestSetBit (3#4)) = 16 := by decide +kernel
theorem width4 : _shl_int_general 8 (HighestSetBit (4#4)) = 32 := by decide +kernel
theorem width5 : _shl_int_general 8 (HighestSetBit (5#4)) = 32 := by decide +kernel
theorem width6 : _shl_int_general 8 (HighestSetBit (6#4)) = 32 := by decide +kernel
theorem width7 : _shl_int_general 8 (HighestSetBit (7#4)) = 32 := by decide +kernel
theorem width8 : _shl_int_general 8 (HighestSetBit (8#4)) = 64 := by decide +kernel
theorem width9 : _shl_int_general 8 (HighestSetBit (9#4)) = 64 := by decide +kernel
theorem width10 : _shl_int_general 8 (HighestSetBit (10#4)) = 64 := by decide +kernel
theorem width11 : _shl_int_general 8 (HighestSetBit (11#4)) = 64 := by decide +kernel
theorem width12 : _shl_int_general 8 (HighestSetBit (12#4)) = 64 := by decide +kernel
theorem width13 : _shl_int_general 8 (HighestSetBit (13#4)) = 64 := by decide +kernel
theorem width14 : _shl_int_general 8 (HighestSetBit (14#4)) = 64 := by decide +kernel
theorem width15 : _shl_int_general 8 (HighestSetBit (15#4)) = 64 := by decide +kernel

namespace ShiftLeft
{sl_defs}
{sl_prog}
end ShiftLeft

namespace ShiftLeftScalar
{sls_defs}
{sls_prog}
end ShiftLeftScalar

namespace ShiftInsert
{si_defs}
{si_prog}
end ShiftInsert

{rn_defs}
{rn_prog}

def immhLayout (immh : BitVec 4) : (wide : Bool) → Option (Layout wide)
  | true =>
    if immh == 0#4 then none
    else if immh.getLsbD 3 then some .doubleword
    else if immh.getLsbD 2 then some (.word true)
    else if immh.getLsbD 1 then some (.half true)
    else some (.byte true)
  | false =>
    if immh == 0#4 then none
    else if immh.getLsbD 3 then none
    else if immh.getLsbD 2 then some (.word false)
    else if immh.getLsbD 1 then some (.half false)
    else some (.byte false)

def immhNarrowLayout (immh : BitVec 4) : Option (Layout false) :=
  if immh == 0#4 then none
  else if immh.getLsbD 3 then none
  else if immh.getLsbD 2 then some (.word false)
  else if immh.getLsbD 1 then some (.half false)
  else some (.byte false)

def leftAmount (immh : BitVec 4) (immb : BitVec 3) : Int :=
  ((BitVec.append immh immb).toNat : Int) - (_shl_int_general 8 (HighestSetBit immh))

def rightAmount (immh : BitVec 4) (immb : BitVec 3) : Int :=
  (2 * (_shl_int_general 8 (HighestSetBit immh))) - ((BitVec.append immh immb).toNat : Int)

def laneWidth (hi : BitVec 4) : Int :=
  if hi.toNat ≥ 8 then 64 else if hi.toNat ≥ 4 then 32 else if hi.toNat ≥ 2 then 16 else 8

def narrowShift (hi : BitVec 4) (lo : BitVec 3) : RightNarrow.Shift :=
  ⟨2 * laneWidth hi - ((hi +++ lo).toNat : Int), by
    revert hi lo; decide +kernel⟩

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftLeftKernel
""")
open("IsaWitness/ModelIface/Decode/FormsStep/VectorArithShiftLeftKernel.lean", "w").write(kern_mod)

# 2. VectorArithShiftLeft.lean (6 forms: Shl/Sli/Sri scalar + vector)
sl_forms = ["""
def shlScalarProg (immh : BitVec 4) (immb : BitVec 3) (d n : Fin 32) : Prog :=
  if immh.getLsbD 3 then
    VectorResult.prog [4799] d (ShiftLeftScalar.value .scalar (leftAmount immh immb) n)
  else .raise (fun _ => .Error_Undefined ())

private noncomputable def shlScalarModelFor (immh : BitVec 4) (immb : BitVec 3) (d n : Fin 32) :
    SailM Unit :=
  if immh.getLsbD 3 then ShiftLeftScalar.model .scalar (leftAmount immh immb) d n
  else sailThrow (.Error_Undefined ())

def shlVecProg (immh : BitVec 4) (immb : BitVec 3) (q : BitVec 1) (d n : Fin 32) : Prog :=
  match immhLayout immh (q == 1#1) with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l => VectorResult.prog [4799] d (ShiftLeft.value l (leftAmount immh immb) n)

private noncomputable def shlVecModelFor (immh : BitVec 4) (immb : BitVec 3) (q : BitVec 1)
    (d n : Fin 32) : SailM Unit :=
  match immhLayout immh (q == 1#1) with
  | none => sailThrow (.Error_Undefined ())
  | some l => ShiftLeft.model l (leftAmount immh immb) d n

def siScalarProg (right : Bool) (immh : BitVec 4) (immb : BitVec 3) (d n : Fin 32) : Prog :=
  if immh.getLsbD 3 then
    VectorResult.prog [ShiftInsert.seedSite right, ShiftInsert.laneSite right] d
      (ShiftInsert.value .scalar right (if right then rightAmount immh immb else leftAmount immh immb) d n)
  else .raise (fun _ => .Error_Undefined ())

private noncomputable def siScalarModelFor (right : Bool) (immh : BitVec 4) (immb : BitVec 3)
    (d n : Fin 32) : SailM Unit :=
  if immh.getLsbD 3 then
    ShiftInsert.model .scalar right (if right then rightAmount immh immb else leftAmount immh immb) d n
  else sailThrow (.Error_Undefined ())

def siVecProg (right : Bool) (immh : BitVec 4) (immb : BitVec 3) (q : BitVec 1) (d n : Fin 32) : Prog :=
  match immhLayout immh (q == 1#1) with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l =>
    VectorResult.prog [ShiftInsert.seedSite right, ShiftInsert.laneSite right] d
      (ShiftInsert.value (.vector l) right (if right then rightAmount immh immb else leftAmount immh immb) d n)

private noncomputable def siVecModelFor (right : Bool) (immh : BitVec 4) (immb : BitVec 3)
    (q : BitVec 1) (d n : Fin 32) : SailM Unit :=
  match immhLayout immh (q == 1#1) with
  | none => sailThrow (.Error_Undefined ())
  | some l =>
    ShiftInsert.model (.vector l) right (if right then rightAmount immh immb else leftAmount immh immb) d n
"""]

WIDTH_SIMPS = "width1, width2, width3, width4, width5, width6, width7, width8, width9, width10, width11, width12, width13, width14, width15"

# Scalar forms (plain, no guards)
for thm, ctor, seg, seg_len, arm, prog_e, model_e, exec_p, extra_s in [
    ("step_shl_scalar", "shl_advsimd_aarch64_instrs_vector_shift_left_sisd", 10, 43, 19,
     "shlScalarProg immh immb ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩",
     "shlScalarModelFor immh immb ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩",
     """by_cases h3 : immh.getLsbD 3 = true
    · simp only [shlScalarModelFor, shlScalarProg, h3, ↓reduceIte]
      exact hVR.result_run (Shape.legal .scalar)
        (ShiftLeftScalar.model_run (leftAmount immh immb) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩) _
        (hRdy.preparedConfig ready _ [])
    · simp only [shlScalarModelFor, shlScalarProg, h3, Bool.false_eq_true, ↓reduceIte]; rfl""",
     "shlScalarModelFor, ShiftLeftScalar.model"),
    ("step_sli_scalar", "sli_advsimd_aarch64_instrs_vector_shift_left_insert_sisd", 10, 43, 24,
     "siScalarProg false immh immb ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩",
     "siScalarModelFor false immh immb ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩",
     """by_cases h3 : immh.getLsbD 3 = true
    · simp only [siScalarModelFor, siScalarProg, h3, ↓reduceIte]
      exact hVR.result_run (Shape.legal .scalar)
        (ShiftInsert.model_run .scalar false (leftAmount immh immb) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩) _
        (hRdy.preparedConfig ready _ [])
    · simp only [siScalarModelFor, siScalarProg, h3, Bool.false_eq_true, ↓reduceIte]; rfl""",
     "siScalarModelFor, ShiftInsert.model"),
    ("step_sri_scalar", "sri_advsimd_aarch64_instrs_vector_shift_right_insert_sisd", 13, 37, 36,
     "siScalarProg true immh immb ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩",
     "siScalarModelFor true immh immb ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩",
     """by_cases h3 : immh.getLsbD 3 = true
    · simp only [siScalarModelFor, siScalarProg, h3, ↓reduceIte]
      exact hVR.result_run (Shape.legal .scalar)
        (ShiftInsert.model_run .scalar true (rightAmount immh immb) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩) _
        (hRdy.preparedConfig ready _ [])
    · simp only [siScalarModelFor, siScalarProg, h3, Bool.false_eq_true, ↓reduceIte]; rfl""",
     "siScalarModelFor, ShiftInsert.model"),
]:
    mask, val, see = form_rows[ctor]
    dec_fn = f"decode_{ctor}"
    sl_forms.append(f"""theorem {thm} {{real : Type}} [Sail.SailReal real]
    (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.{ctor} s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.{ctor}
      = Form.value
      Form.{ctor})
    (himmh : fld word 19 4 = immh) (himmb : fld word 16 3 = immb)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.{ctor})
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          ({prog_e})))).run s := by
  refine eodStep (m := {model_e}) ready hbti ?_ ?_
  · let segs := blocks (real := real) pc word
    have hseg : {seg} < segs.length := by change {seg} < 16; decide
    let arm := segs[{seg}].get ⟨{arm}, by change {arm} < {seg_len}; decide⟩
    have hp : word &&& {mask} = {val} := pinned
    have hroute := decodeCertified (real := real) pc s {seg} hseg none {see} arm hp
      (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
      (by decide +kernel) rfl
    rw [hroute]
    change {dec_fn}
      (fld word 0 5) (fld word 5 5) (fld word 16 3) (fld word 19 4) _ = _
    rw [hrd, hrn, himmb, himmh]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    rcases immh_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {{ decide := true }}) only [
        {dec_fn},
        {extra_s}, leftAmount, rightAmount, {WIDTH_SIMPS},
        Shape.bits, Shape.lanes, dataSize, BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq,
        ↓reduceIte, nat, BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
  · {exec_p}
""")

# Vector forms (immh ≠ 0#4, guarded by asimdimmGuards)
for thm, ctor, seg, seg_len, arm, prog_e, model_e, exec_p, extra_s in [
    ("step_shl_vec", "shl_advsimd_aarch64_instrs_vector_shift_left_simd", 10, 43, 20,
     "shlVecProg immh immb q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩",
     "shlVecModelFor immh immb q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩",
     """cases hl : immhLayout immh (q == 1#1) with
    | none => simp only [shlVecModelFor, shlVecProg, hl]; rfl
    | some l =>
      simp only [shlVecModelFor, shlVecProg, hl]
      exact hVR.result_run (VectorArithShiftLeftKernel.dataSize_legal (q == 1#1))
        (ShiftLeft.model_run l (leftAmount immh immb) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩) _
        (hRdy.preparedConfig ready _ [])""",
     "shlVecModelFor, ShiftLeft.model"),
    ("step_sli_vec", "sli_advsimd_aarch64_instrs_vector_shift_left_insert_simd", 10, 43, 25,
     "siVecProg false immh immb q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩",
     "siVecModelFor false immh immb q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩",
     """cases hl : immhLayout immh (q == 1#1) with
    | none => simp only [siVecModelFor, siVecProg, hl]; rfl
    | some l =>
      simp only [siVecModelFor, siVecProg, hl]
      exact hVR.result_run (VectorArithShiftLeftKernel.dataSize_legal (q == 1#1))
        (ShiftInsert.model_run (.vector l) false (leftAmount immh immb) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩) _
        (hRdy.preparedConfig ready _ [])""",
     "siVecModelFor, ShiftInsert.model"),
    ("step_sri_vec", "sri_advsimd_aarch64_instrs_vector_shift_right_insert_simd", 14, 36, 0,
     "siVecProg true immh immb q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩",
     "siVecModelFor true immh immb q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩",
     """cases hl : immhLayout immh (q == 1#1) with
    | none => simp only [siVecModelFor, siVecProg, hl]; rfl
    | some l =>
      simp only [siVecModelFor, siVecProg, hl]
      exact hVR.result_run (VectorArithShiftLeftKernel.dataSize_legal (q == 1#1))
        (ShiftInsert.model_run (.vector l) true (rightAmount immh immb) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩) _
        (hRdy.preparedConfig ready _ [])""",
     "siVecModelFor, ShiftInsert.model"),
]:
    mask, val, see = form_rows[ctor]
    dec_fn = f"decode_{ctor}"
    sl_forms.append(f"""theorem {thm} {{real : Type}} [Sail.SailReal real]
    (q : BitVec 1) (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.{ctor} s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.{ctor}
      = Form.value
      Form.{ctor})
    (hq : fld word 30 1 = q) (himmh : fld word 19 4 = immh)
    (himmb : fld word 16 3 = immb) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd)
    (hnz : immh ≠ 0#4) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.{ctor})
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          ({prog_e})))).run s := by
  refine eodStep (m := {model_e}) ready hbti ?_ ?_
  · let segs := blocks (real := real) pc word
    have hseg : {seg} < segs.length := by change {seg} < 16; decide
    let arm := segs[{seg}].get ⟨{arm}, by change {arm} < {seg_len}; decide⟩
    have hp : word &&& {mask} = {val} := pinned
    have hroute := decodeCertifiedWith (real := real) pc s {seg} hseg none {see} arm hp
      (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
      VectorArithShiftRightKernel.asimdimmGuards (VectorArithShiftRightKernel.rejects_asimdimm (by rw [← himmh] at hnz; exact hnz)) (by decide +kernel) rfl
    rw [hroute]
    change {dec_fn}
      (fld word 0 5) (fld word 5 5) (fld word 16 3) (fld word 19 4) (fld word 30 1) _ = _
    rw [hrd, hrn, himmb, himmh, hq]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    rcases immh_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hnz
    all_goals rcases widths q with rfl | rfl
    all_goals
      simp (config := {{ decide := true }}) only [
        {dec_fn},
        {extra_s}, immhLayout, leftAmount, rightAmount, {WIDTH_SIMPS},
        Shape.bits, Shape.lanes, Layout.bits, Layout.lanes, dataSize,
        BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq,
        ↓reduceIte, nat, BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
  · {exec_p}
""")

sl_mod = wrap_c6(f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftRightKernel
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftLeftKernel
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorArithmetic` SHL/SLI/SRI scalar+vector (6 forms; ported D937 / D969)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftRightKernel
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftLeftKernel
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftLeft

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]

{"".join(sl_forms)}

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftLeft
""")
open("IsaWitness/ModelIface/Decode/FormsStep/VectorArithShiftLeft.lean", "w").write(sl_mod)

# 3. VectorArithShiftNarrow.lean (2 forms: Shrn, Rshrn) & VectorArithShiftLong.lean (2 forms: Sshll, Ushll)
sn_forms = ["""
def shrnProg (rnd : Bool) (immh : BitVec 4) (immb : BitVec 3) (q : BitVec 1) (d n : Fin 32) : Prog :=
  match immhNarrowLayout immh with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l =>
    VectorResult.prog [4740, 4741] d
      (RightNarrow.valueWithRounding l (narrowShift immh immb) rnd (q == 1#1) d n)

private noncomputable def shrnModelFor (rnd : Bool) (immh : BitVec 4) (immb : BitVec 3)
    (q : BitVec 1) (d n : Fin 32) : SailM Unit :=
  match immhNarrowLayout immh with
  | none => sailThrow (.Error_Undefined ())
  | some l => RightNarrow.modelWithRounding l (narrowShift immh immb) rnd (q == 1#1) d n
"""]

slong_forms = ["""
def sshllProg (uns : Bool) (immh : BitVec 4) (immb : BitVec 3) (q : BitVec 1) (d n : Fin 32) : Prog :=
  match immhNarrowLayout immh with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l =>
    VectorResult.prog [4982, 4983] d
      (WidenShift.value l (leftAmount immh immb) uns (q == 1#1) d n)

private noncomputable def sshllModelFor (uns : Bool) (immh : BitVec 4) (immb : BitVec 3)
    (q : BitVec 1) (d n : Fin 32) : SailM Unit :=
  match immhNarrowLayout immh with
  | none => sailThrow (.Error_Undefined ())
  | some l => WidenShift.model l (leftAmount immh immb) uns (q == 1#1) d n
"""]

for thm, ctor, seg, seg_len, arm, guarded, rnd, op_bit in [
    ("step_shrn", "shrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical", 9, 36, 0, True, "false", "0#1"),
]:
    mask, val, see = form_rows[ctor]
    dec_fn = f"decode_{ctor}"
    sn_forms.append(f"""theorem {thm} {{real : Type}} [Sail.SailReal real]
    (q : BitVec 1) (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.{ctor} s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.{ctor}
      = Form.value
      Form.{ctor})
    (hq : fld word 30 1 = q) (himmh : fld word 19 4 = immh)
    (himmb : fld word 16 3 = immb) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd)
    (hnz : immh ≠ 0#4) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.{ctor})
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (shrnProg {rnd} immh immb q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep (m := shrnModelFor {rnd} immh immb q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩) ready hbti ?_ ?_
  · let segs := blocks (real := real) pc word
    have hseg : {seg} < segs.length := by change {seg} < 16; decide
    let arm := segs[{seg}].get ⟨{arm}, by change {arm} < {seg_len}; decide⟩
    have hp : word &&& {mask} = {val} := pinned
    have hroute := decodeCertifiedWith (real := real) pc s {seg} hseg none {see} arm hp
      (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
      VectorArithShiftRightKernel.asimdimmGuards (VectorArithShiftRightKernel.rejects_asimdimm (by rw [← himmh] at hnz; exact hnz)) (by decide +kernel) rfl
    rw [hroute]
    have hop : fld word 11 1 = {op_bit} := sliceOfMask (lo := 11) (len := 1) hp (by decide)
    change {dec_fn}
      (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 16 3) (fld word 19 4) (fld word 30 1) _ = _
    rw [hrd, hrn, hop, himmb, himmh, hq]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    rcases immh_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hnz
    all_goals rcases widths q with rfl | rfl
    all_goals simp (config := {{ decide := true }}) only [
        {dec_fn},
        shrnModelFor, RightNarrow.modelWithRounding, immhNarrowLayout, narrowShift, laneWidth,
        {WIDTH_SIMPS},
        Layout.bits, Layout.lanes, dataSize, BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq,
        ↓reduceIte, nat, BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
  · cases hl : immhNarrowLayout immh with
    | none => simp only [shrnModelFor, shrnProg, hl]; rfl
    | some l =>
      simp only [shrnModelFor, shrnProg, hl]
      exact hVR.result_run (VectorArithShiftLeftKernel.dataSize_legal (q == 1#1))
        (RightNarrow.modelWithRounding_run l (narrowShift immh immb) {rnd} (q == 1#1)
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩) _
        (hRdy.preparedConfig ready _ [])
""")

rshrn_ctor = "rshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical"
rmask, rval, rsee = form_rows[rshrn_ctor]
sn_forms.append(f"""theorem step_rshrn {{real : Type}} [Sail.SailReal real]
    (q : BitVec 1) (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.{rshrn_ctor} s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.{rshrn_ctor}
      = Form.value
      Form.{rshrn_ctor})
    (hq : fld word 30 1 = q) (himmh : fld word 19 4 = immh)
    (himmb : fld word 16 3 = immb) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.{rshrn_ctor})
        r) [.bInt .SEE]
        (if immh == 0#4 then .raise (fun _ => .Error_See "asimdimm")
         else BtiStep.bumps [] (EodCases.eodW bti
          (shrnProg true immh immb q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  by_cases hz : immh = 0#4
  · subst hz
    let segs := blocks (real := real) pc word
    have hseg : 8 < segs.length := by change 8 < 16; decide
    let arm := segs[8].get ⟨41, by change 41 < 42; decide⟩
    have hp : word &&& {rmask} = {rval} := pinned
    have hroute := decodeCertified (real := real) pc s 8 hseg none {rsee} arm hp
      (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
      (by decide +kernel) rfl
    rw [hroute]
    have hop : fld word 11 1 = 1#1 := sliceOfMask (lo := 11) (len := 1) hp (by decide)
    change decode_{rshrn_ctor}
      (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 16 3) (fld word 19 4) (fld word 30 1) _ = _
    rw [hrd, hrn, hop, himmb, himmh, hq]
    simp only [decode_{rshrn_ctor}, BitVec.reduceBEq, ↓reduceIte, Prog.run,
      bind, EStateM.bind, PreSail.sailThrow, EStateM.throw]; rfl
  · have hbz : (immh == 0#4) = false := by simp [hz]
    simp only [hbz, Bool.false_eq_true, ↓reduceIte]
    refine eodStep (m := shrnModelFor true immh immb q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩) ready hbti ?_ ?_
    · let segs := blocks (real := real) pc word
      have hseg : 8 < segs.length := by change 8 < 16; decide
      let arm := segs[8].get ⟨41, by change 41 < 42; decide⟩
      have hp : word &&& {rmask} = {rval} := pinned
      have hroute := decodeCertified (real := real) pc s 8 hseg none {rsee} arm hp
        (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
        (by decide +kernel) rfl
      rw [hroute]
      have hop : fld word 11 1 = 1#1 := sliceOfMask (lo := 11) (len := 1) hp (by decide)
      change decode_{rshrn_ctor}
        (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 16 3) (fld word 19 4) (fld word 30 1) _ = _
      rw [hrd, hrn, hop, himmb, himmh, hq]
      have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
      rcases immh_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hz
      all_goals rcases widths q with rfl | rfl
      all_goals simp (config := {{ decide := true }}) only [
          decode_{rshrn_ctor},
          shrnModelFor, RightNarrow.modelWithRounding, immhNarrowLayout, narrowShift, laneWidth,
          {WIDTH_SIMPS},
          Layout.bits, Layout.lanes, dataSize, BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq,
          ↓reduceIte, nat, BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
    · cases hl : immhNarrowLayout immh with
      | none => simp only [shrnModelFor, shrnProg, hl]; rfl
      | some l =>
        simp only [shrnModelFor, shrnProg, hl]
        exact hVR.result_run (VectorArithShiftLeftKernel.dataSize_legal (q == 1#1))
          (RightNarrow.modelWithRounding_run l (narrowShift immh immb) true (q == 1#1)
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩) _
          (hRdy.preparedConfig ready _ [])
""")

for thm, ctor, arm, uns, u_bit in [
    ("step_sshll", "sshll_advsimd_aarch64_instrs_vector_shift_left_long", 17, "false", "0#1"),
    ("step_ushll", "ushll_advsimd_aarch64_instrs_vector_shift_left_long", 18, "true", "1#1"),
]:
    mask, val, see = form_rows[ctor]
    dec_fn = f"decode_{ctor}"
    slong_forms.append(f"""theorem {thm} {{real : Type}} [Sail.SailReal real]
    (q : BitVec 1) (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.{ctor} s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.{ctor}
      = Form.value
      Form.{ctor})
    (hq : fld word 30 1 = q) (himmh : fld word 19 4 = immh)
    (himmb : fld word 16 3 = immb) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd)
    (hnz : immh ≠ 0#4) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.{ctor})
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (sshllProg {uns} immh immb q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep (m := sshllModelFor {uns} immh immb q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩) ready hbti ?_ ?_
  · let segs := blocks (real := real) pc word
    have hseg : 14 < segs.length := by change 14 < 16; decide
    let arm := segs[14].get ⟨{arm}, by change {arm} < 36; decide⟩
    have hp : word &&& {mask} = {val} := pinned
    have hroute := decodeCertifiedWith (real := real) pc s 14 hseg none {see} arm hp
      (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
      VectorArithShiftRightKernel.asimdimmGuards (VectorArithShiftRightKernel.rejects_asimdimm (by rw [← himmh] at hnz; exact hnz)) (by decide +kernel) rfl
    rw [hroute]
    have hu : fld word 29 1 = {u_bit} := sliceOfMask (lo := 29) (len := 1) hp (by decide)
    change {dec_fn}
      (fld word 0 5) (fld word 5 5) (fld word 16 3) (fld word 19 4) (fld word 29 1) (fld word 30 1) _ = _
    rw [hrd, hrn, himmb, himmh, hu, hq]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    rcases immh_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hnz
    all_goals rcases widths q with rfl | rfl
    all_goals
      simp (config := {{ decide := true }}) only [
        {dec_fn},
        sshllModelFor, WidenShift.model, immhNarrowLayout, leftAmount, {WIDTH_SIMPS},
        Layout.bits, Layout.lanes, dataSize, BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq,
        ↓reduceIte, nat, BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
  · cases hl : immhNarrowLayout immh with
    | none => simp only [sshllModelFor, sshllProg, hl]; rfl
    | some l =>
      simp only [sshllModelFor, sshllProg, hl]
      exact hVR.result_run (VectorArithShiftLeftKernel.dataSize_legal true)
        (WidenShift.model_run l (leftAmount immh immb) {uns} (q == 1#1)
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩) _
        (hRdy.preparedConfig ready _ [])
""")

def mk_snl_mod(mod_name, doc, body):
    return wrap_c6(f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithResize
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftRightKernel
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftLeftKernel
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
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithResize
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftLeftKernel
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.{mod_name}

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]

{body}

end IsaWitness.ModelIface.Decode.FormsStep.{mod_name}
""")

open("IsaWitness/ModelIface/Decode/FormsStep/VectorArithShiftNarrow.lean", "w").write(
    mk_snl_mod("VectorArithShiftNarrow", "SHRN/RSHRN (2 forms)", "".join(sn_forms)))
open("IsaWitness/ModelIface/Decode/FormsStep/VectorArithShiftLong.lean", "w").write(
    mk_snl_mod("VectorArithShiftLong", "SSHLL/USHLL (2 forms)", "".join(slong_forms)))
print("Generated ShiftLeftKernel + ShiftLeft (6) + ShiftNarrow (2) + ShiftLong (2)")
