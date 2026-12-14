#!/usr/bin/env python3
"""D937/D969 mechanical porter for VectorArithDotForms (7 forms) + VectorArithMatRecipForms (5 forms)."""
import sys, os
sys.path.insert(0, os.path.dirname(__file__))
from v10port import load_form_rows, wrap_c6

form_rows = load_form_rows()

# Helper to build checked prog for DotProduct
DOT_PROLOG = """
def dotProg (bti : Bool) (source : DotProduct.Source) (wide signed : Bool)
    (d n m : Fin 32) (size : BitVec 2) : Prog :=
  let reject := EodCases.eodW bti (.raise (fun _ => .Error_Undefined ()))
  if size == 2#2 then
    testRegs (fun r => featureAt r .FEAT_DotProd)
      (EodCases.eodW bti (DotProduct.program source wide signed d n m)) reject
  else reject

private theorem dotProg_run (bti : Bool) (source : DotProduct.Source) (wide signed : Bool)
    (d n m : Fin 32) (size : BitVec 2) (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (dotProg bti source wide signed d n m size).run s =
      (if featureAt s.regs .FEAT_DotProd then
        if size == 2#2 then
          EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => DotProduct.model source wide signed d n m) s
        else EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ())) s
      else EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ())) s) := by
  have reject : (EodCases.eodW bti (.raise (fun _ => .Error_Undefined ()))).run s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ())) s :=
    (hEod.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0 rfl).symm
  have accept : (EodCases.eodW bti (DotProduct.program source wide signed d n m)).run s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => DotProduct.model source wide signed d n m) s :=
    (hEod.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0
      (DotProduct.model_run source wide signed d n m s cfg)).symm
  cases hs : size == 2#2 <;> cases hf : featureAt s.regs .FEAT_DotProd <;>
    simp only [dotProg, hs, hf, testRegs, Prog.run, bind, EStateM.bind, get, getThe,
      MonadStateOf.get, EStateM.get, Bool.false_eq_true, ↓reduceIte, reject, accept]

def mixedDotProg (bti : Bool) (src : MixedDotProduct.Source) (wide : Bool)
    (d n m : Fin 32) : Prog :=
  testRegs (fun r => featureAt r .FEAT_I8MM)
    (EodCases.eodW bti (VectorResult.prog [src.site] d (MixedDotProduct.value src wide d n m)))
    (EodCases.eodW bti (.raise (fun _ => .Error_Undefined ())))

private theorem mixedDotProg_run (bti : Bool) (src : MixedDotProduct.Source) (wide : Bool)
    (d n m : Fin 32) (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (mixedDotProg bti src wide d n m).run s =
      (if featureAt s.regs .FEAT_I8MM then
        EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => MixedDotProduct.model src wide d n m) s
      else EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ())) s) := by
  have reject : (EodCases.eodW bti (.raise (fun _ => .Error_Undefined ()))).run s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ())) s :=
    (hEod.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0 rfl).symm
  have accept : (EodCases.eodW bti (VectorResult.prog [src.site] d (MixedDotProduct.value src wide d n m))).run s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => MixedDotProduct.model src wide d n m) s :=
    (hEod.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0
      (hVR.result_run (VectorArithDotKernel.dataSize_legal wide) (MixedDotProduct.model_run src wide d n m) s cfg)).symm
  cases hf : featureAt s.regs .FEAT_I8MM <;>
    simp only [mixedDotProg, hf, testRegs, Prog.run, bind, EStateM.bind, get, getThe,
      MonadStateOf.get, EStateM.get, Bool.false_eq_true, ↓reduceIte, reject, accept]
"""

dot_forms = [DOT_PROLOG]

# 1a. SdotVector, UdotVector
for thm, ctor, seg, seg_len, arm, signed, u_bit in [
    ("step_sdot_vec", "sdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp", 9, 36, 35, "true", "0#1"),
    ("step_udot_vec", "udot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp", 10, 43, 0, "false", "1#1"),
]:
    mask, val, see = form_rows[ctor]
    dec_fn = f"decode_{ctor}"
    dot_forms.append(f"""theorem {thm} {{real : Type}} [Sail.SailReal real]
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
        (dotProg bti .uniform (q == 1#1) {signed}
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ size)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : {seg} < segs.length := by change {seg} < 16; decide
  let arm := segs[{seg}].get ⟨{arm}, by change {arm} < {seg_len}; decide⟩
  have hp : word &&& {mask} = {val} := pinned
  have hroute := decodeCertified (real := real) pc s {seg} hseg none {see} arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = {u_bit} := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change {dec_fn}
    (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1)
    {{ s with regs := Register.SEE.set {see} s.regs }} =
    (dotProg bti .uniform (q == 1#1) {signed}
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ size).run
      {{ s with regs := Register.SEE.set {see} s.regs }}
  rw [hrd, hrn, hrm, hsz, hu, hq]
  have hbti' : featureAt ({{ s with regs := Register.SEE.set {see} s.regs }}).regs .FEAT_BTI = bti := hbti
  have hcfg : ReadyBtiStep.ExecutionConfig ({{ s with regs := Register.SEE.set {see} s.regs }}).regs :=
    hRdy.preparedConfig ready {see} []
  rw [dotProg_run bti .uniform (q == 1#1) {signed} _ _ _ size _ hbti' hcfg]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  cases hf : featureAt ({{ s with regs := Register.SEE.set {see} s.regs }}).regs .FEAT_DotProd <;>
    rcases bit2_cases size with rfl | rfl | rfl | rfl <;>
    rcases bit1_cases q with rfl | rfl <;>
    simp (config := {{ decide := true }}) only [
      {dec_fn}, HaveDOTPExt, hEodM.feature_run, hf,
      DotProduct.model, DotProduct.lanes, DotProduct.Source.width, dataSize,
      BitVec.reduceBEq, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq,
      ↓reduceIte, nat, bind, EStateM.bind] <;> rfl
""")

# 1b. SdotElement, UdotElement
for thm, ctor, arm, signed, u_bit in [
    ("step_sdot_elt", "sdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp", 1, "true", "0#1"),
    ("step_udot_elt", "udot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp", 2, "false", "1#1"),
]:
    mask, val, see = form_rows[ctor]
    dec_fn = f"decode_{ctor}"
    dot_forms.append(f"""theorem {thm} {{real : Type}} [Sail.SailReal real]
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
        (dotProg bti (.indexed ⟨(h +++ l).toNat, by omega⟩) (q == 1#1) {signed}
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨(m +++ rm).toNat, by omega⟩ size)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 10 < segs.length := by change 10 < 16; decide
  let arm := segs[10].get ⟨{arm}, by change {arm} < 43; decide⟩
  have hp : word &&& {mask} = {val} := pinned
  have hroute := decodeCertified (real := real) pc s 10 hseg none {see} arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = {u_bit} := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change {dec_fn}
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 16 4) (fld word 20 1) (fld word 21 1) (fld word 22 2) (fld word 29 1) (fld word 30 1)
    {{ s with regs := Register.SEE.set {see} s.regs }} =
    (dotProg bti (.indexed ⟨(h +++ l).toNat, by omega⟩) (q == 1#1) {signed}
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨(m +++ rm).toNat, by omega⟩ size).run
      {{ s with regs := Register.SEE.set {see} s.regs }}
  rw [hrd, hrn, hh, hrm, hm, hl, hsz, hu, hq]
  have hbti' : featureAt ({{ s with regs := Register.SEE.set {see} s.regs }}).regs .FEAT_BTI = bti := hbti
  have hcfg : ReadyBtiStep.ExecutionConfig ({{ s with regs := Register.SEE.set {see} s.regs }}).regs :=
    hRdy.preparedConfig ready {see} []
  rw [dotProg_run bti (.indexed ⟨(h +++ l).toNat, by omega⟩) (q == 1#1) {signed} _ _ _ size _ hbti' hcfg]
  have nat (r : Nat) : Sail.Int.toNatChecked (r : Int) = r := by simp
  cases hf : featureAt ({{ s with regs := Register.SEE.set {see} s.regs }}).regs .FEAT_DotProd <;>
    rcases bit2_cases size with rfl | rfl | rfl | rfl <;>
    rcases bit1_cases q with rfl | rfl <;>
    simp (config := {{ decide := true }}) only [
      {dec_fn}, HaveDOTPExt, hEodM.feature_run, hf,
      DotProduct.model, DotProduct.lanes, DotProduct.Source.width, dataSize,
      BitVec.reduceBEq, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq,
      ↓reduceIte, nat, bind, EStateM.bind] <;> rfl
""")

# 1c. SudotElement, UsdotElement
for thm, ctor, arm, src_ctor, b23 in [
    ("step_sudot_elt", "sudot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp", 19, "MixedDotProduct.Source.indexed false", "0#1"),
    ("step_usdot_elt", "usdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp", 20, "MixedDotProduct.Source.indexed true", "1#1"),
]:
    mask, val, see = form_rows[ctor]
    dec_fn = f"decode_{ctor}"
    dot_forms.append(f"""theorem {thm} {{real : Type}} [Sail.SailReal real]
    (q : BitVec 1) (l m : BitVec 1) (rm : BitVec 4)
    (h : BitVec 1) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.{ctor} s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.{ctor}
      = Form.value
      Form.{ctor})
    (hq : fld word 30 1 = q) (hl : fld word 21 1 = l) (hm : fld word 20 1 = m)
    (hrm : fld word 16 4 = rm) (hh : fld word 11 1 = h)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.{ctor})
        r) [.bInt .SEE]
        (mixedDotProg bti ({src_ctor} ⟨(h +++ l).toNat, by omega⟩) (q == 1#1)
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨(m +++ rm).toNat, by omega⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 14 < segs.length := by change 14 < 16; decide
  let arm := segs[14].get ⟨{arm}, by change {arm} < 36; decide⟩
  have hp : word &&& {mask} = {val} := pinned
  have hroute := decodeCertified (real := real) pc s 14 hseg none {see} arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hus : fld word 23 1 = {b23} := sliceOfMask (lo := 23) (len := 1) hp (by decide)
  change {dec_fn}
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 16 4) (fld word 20 1) (fld word 21 1) (fld word 23 1) (fld word 30 1)
    {{ s with regs := Register.SEE.set {see} s.regs }} =
    (mixedDotProg bti ({src_ctor} ⟨(h +++ l).toNat, by omega⟩) (q == 1#1)
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨(m +++ rm).toNat, by omega⟩).run
      {{ s with regs := Register.SEE.set {see} s.regs }}
  rw [hrd, hrn, hh, hrm, hm, hl, hus, hq]
  have hbti' : featureAt ({{ s with regs := Register.SEE.set {see} s.regs }}).regs .FEAT_BTI = bti := hbti
  have hcfg : ReadyBtiStep.ExecutionConfig ({{ s with regs := Register.SEE.set {see} s.regs }}).regs :=
    hRdy.preparedConfig ready {see} []
  rw [mixedDotProg_run bti ({src_ctor} ⟨(h +++ l).toNat, by omega⟩) (q == 1#1) _ _ _ _ hbti' hcfg]
  have nat (r : Nat) : Sail.Int.toNatChecked (r : Int) = r := by simp
  cases hf : featureAt ({{ s with regs := Register.SEE.set {see} s.regs }}).regs .FEAT_I8MM <;>
    rcases bit1_cases q with rfl | rfl <;>
    simp (config := {{ decide := true }}) only [
      {dec_fn}, HaveInt8MatMulExt, hEodM.feature_run, hf,
      MixedDotProduct.model, DotProduct.lanes, dataSize,
      BitVec.reduceBEq, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq,
      ↓reduceIte, nat, bind, EStateM.bind] <;> rfl
""")

# 1d. UsdotVector
usv_ctor = "usdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_usdot"
usv_mask, usv_val, usv_see = form_rows[usv_ctor]
dot_forms.append(f"""theorem step_usdot_vec {{real : Type}} [Sail.SailReal real]
    (q : BitVec 1) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.{usv_ctor} s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.{usv_ctor}
      = Form.value
      Form.{usv_ctor})
    (hq : fld word 30 1 = q) (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.{usv_ctor})
        r) [.bInt .SEE]
        (mixedDotProg bti .uniform (q == 1#1)
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 14 < segs.length := by change 14 < 16; decide
  let arm := segs[14].get ⟨32, by change 32 < 36; decide⟩
  have hp : word &&& {usv_mask} = {usv_val} := pinned
  have hroute := decodeCertified (real := real) pc s 14 hseg none {usv_see} arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  change decode_{usv_ctor}
    (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 30 1)
    {{ s with regs := Register.SEE.set {usv_see} s.regs }} =
    (mixedDotProg bti .uniform (q == 1#1)
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩).run
      {{ s with regs := Register.SEE.set {usv_see} s.regs }}
  rw [hrd, hrn, hrm, hq]
  have hbti' : featureAt ({{ s with regs := Register.SEE.set {usv_see} s.regs }}).regs .FEAT_BTI = bti := hbti
  have hcfg : ReadyBtiStep.ExecutionConfig ({{ s with regs := Register.SEE.set {usv_see} s.regs }}).regs :=
    hRdy.preparedConfig ready {usv_see} []
  rw [mixedDotProg_run bti .uniform (q == 1#1) _ _ _ _ hbti' hcfg]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  cases hf : featureAt ({{ s with regs := Register.SEE.set {usv_see} s.regs }}).regs .FEAT_I8MM <;>
    rcases bit1_cases q with rfl | rfl <;>
    simp (config := {{ decide := true }}) only [
      decode_{usv_ctor}, HaveInt8MatMulExt, hEodM.feature_run, hf,
      MixedDotProduct.model, DotProduct.lanes, dataSize,
      BitVec.reduceBEq, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq,
      ↓reduceIte, nat, bind, EStateM.bind] <;> rfl
""")

dot_mod = wrap_c6(f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithDotKernel
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorArithmetic` SDOT/UDOT/SUDOT/USDOT (7 forms; ported D937 / D969)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithDotKernel
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithDotForms

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hSVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
variable [hRT : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.RangeTransfer.Facts]

{"".join(dot_forms)}

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithDotForms
""")
open("IsaWitness/ModelIface/Decode/FormsStep/VectorArithDotForms.lean", "w").write(dot_mod)

# 2. VectorArithMatRecipForms.lean (5 forms: Smmla, Ummla, Usmmla, Urecpe, Ursqrte)
mr_forms = ["""
def mmProg (bti : Bool) (pre : List Nat) (unsA unsB : Bool) (d m n : Fin 32) : Prog :=
  testRegs (fun r => featureAt r .FEAT_I8MM)
    (BtiStep.bumps pre (EodCases.eodW bti
      (VectorResult.prog MatrixMultiplyAccumulate.sites d
        (MatrixMultiplyAccumulate.value unsA unsB d m n))))
    (EodCases.eodW bti (.raise (fun _ => .Error_Undefined ())))

private theorem mmProg_run (bti : Bool) (pre : List Nat) (unsA unsB : Bool) (d m n : Fin 32)
    (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (mmProg bti pre unsA unsB d m n).run s =
      (if featureAt s.regs .FEAT_I8MM then
        EStateM.bind (__ArmCertEndOfDecode ())
          (fun _ => MatrixMultiplyAccumulate.model unsA unsB d m n)
          (BtiStep.bumpsState pre s)
      else EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ())) s) := by
  have reject : (EodCases.eodW bti (.raise (fun _ => .Error_Undefined ()))).run s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ())) s :=
    (hEod.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0 rfl).symm
  have hregs : (BtiStep.bumpsState pre s).regs = s.regs := bumpsState_regs pre s
  have cfgPre : ReadyBtiStep.ExecutionConfig (BtiStep.bumpsState pre s).regs := by rwa [hregs]
  have hbPre : featureAt (BtiStep.bumpsState pre s).regs .FEAT_BTI = bti := by rwa [hregs]
  have accept : (BtiStep.bumps pre (EodCases.eodW bti
      (VectorResult.prog MatrixMultiplyAccumulate.sites d
        (MatrixMultiplyAccumulate.value unsA unsB d m n)))).run s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => MatrixMultiplyAccumulate.model unsA unsB d m n)
        (BtiStep.bumpsState pre s) := by
    rw [run_bumps]
    exact (hEod.eod_bind bti _ _ _ hbPre cfgPre.aarch64 cfgPre.aa64el0
      (hVR.result_run (VectorArithDotKernel.dataSize_legal true)
        (MatrixMultiplyAccumulate.model_run unsA unsB d m n) _ cfgPre)).symm
  cases hf : featureAt s.regs .FEAT_I8MM <;>
    simp only [mmProg, hf, testRegs, Prog.run, bind, EStateM.bind, get, getThe,
      MonadStateOf.get, EStateM.get, Bool.false_eq_true, ↓reduceIte, reject, accept]

def recipProg (sqrt : Bool) (sz q : BitVec 1) (d n : Fin 32) : Prog :=
  if sz == 1#1 then .raise (fun _ => .Error_Undefined ())
  else IntegerReciprocalVector.program sqrt (q == 1#1) d n

private noncomputable def recipModelFor {real : Type} [Sail.SailReal real]
    (sqrt : Bool) (sz q : BitVec 1) (d n : Fin 32) : SailM Unit :=
  if sz == 1#1 then sailThrow (.Error_Undefined ())
  else IntegerReciprocalVector.model (real := real) sqrt (q == 1#1) d n
"""]

for thm, ctor, arm, pre_sites, unsA, unsB, b11, b29 in [
    ("step_smmla", "smmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla", 12, "[4846, 4847]", "false", "false", "0#1", "0#1"),
    ("step_ummla", "ummla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla", 13, "[4848, 4849]", "true", "true", "0#1", "1#1"),
    ("step_usmmla", "usmmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla", 14, "[4850, 4851]", "true", "false", "1#1", "0#1"),
]:
    mask, val, see = form_rows[ctor]
    dec_fn = f"decode_{ctor}"
    mr_forms.append(f"""theorem {thm} {{real : Type}} [Sail.SailReal real]
    (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.{ctor} s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.{ctor}
      = Form.value
      Form.{ctor})
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.{ctor})
        r) [.bInt .SEE]
        (mmProg bti {pre_sites} {unsA} {unsB}
          ⟨rd.toNat, rd.isLt⟩ ⟨rm.toNat, rm.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 11 < segs.length := by change 11 < 16; decide
  let arm := segs[11].get ⟨{arm}, by change {arm} < 34; decide⟩
  have hp : word &&& {mask} = {val} := pinned
  have hroute := decodeCertified (real := real) pc s 11 hseg none {see} arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 11 1 = {b11} := sliceOfMask (lo := 11) (len := 1) hp (by decide)
  have hu : fld word 29 1 = {b29} := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change {dec_fn}
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 16 5) (fld word 29 1)
    {{ s with regs := Register.SEE.set {see} s.regs }} =
    (mmProg bti {pre_sites} {unsA} {unsB}
      ⟨rd.toNat, rd.isLt⟩ ⟨rm.toNat, rm.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run
      {{ s with regs := Register.SEE.set {see} s.regs }}
  rw [hrd, hrn, hop, hrm, hu]
  have hbti' : featureAt ({{ s with regs := Register.SEE.set {see} s.regs }}).regs .FEAT_BTI = bti := hbti
  have hcfg : ReadyBtiStep.ExecutionConfig ({{ s with regs := Register.SEE.set {see} s.regs }}).regs :=
    hRdy.preparedConfig ready (Form.seeIndex
      Form.{ctor}) []
  rw [mmProg_run bti {pre_sites} {unsA} {unsB} _ _ _ _ hbti' hcfg]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  cases hf : featureAt ({{ s with regs := Register.SEE.set {see} s.regs }}).regs .FEAT_I8MM <;>
    simp (config := {{ decide := true }}) only [
      {dec_fn}, HaveInt8MatMulExt, hEodM.feature_run, hf,
      MatrixMultiplyAccumulate.model,
      BitVec.reduceBEq, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq,
      ↓reduceIte, nat, bind, EStateM.bind, pure, EStateM.pure, occLabel_run,
      PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
      EStateM.get, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil] <;> rfl
""")

for thm, ctor, arm, sqrt in [
    ("step_urecpe", "urecpe_advsimd_aarch64_instrs_vector_arithmetic_unary_special_recip_int", 30, "false"),
    ("step_ursqrte", "ursqrte_advsimd_aarch64_instrs_vector_arithmetic_unary_special_sqrt_est_int", 31, "true"),
]:
    mask, val, see = form_rows[ctor]
    dec_fn = f"decode_{ctor}"
    mr_forms.append(f"""theorem {thm} {{real : Type}} [Sail.SailReal real]
    (q sz : BitVec 1) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.{ctor} s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.{ctor}
      = Form.value
      Form.{ctor})
    (hq : fld word 30 1 = q) (hsz : fld word 22 1 = sz)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.{ctor})
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (recipProg {sqrt} sz q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep (m := recipModelFor (real := real) {sqrt} sz q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
    ready hbti ?_ ?_
  · let segs := blocks (real := real) pc word
    have hseg : 14 < segs.length := by change 14 < 16; decide
    let arm := segs[14].get ⟨{arm}, by change {arm} < 36; decide⟩
    have hp : word &&& {mask} = {val} := pinned
    have hroute := decodeCertified (real := real) pc s 14 hseg none {see} arm hp
      (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
      (by decide +kernel) rfl
    rw [hroute]
    change {dec_fn} (real := real)
      (fld word 0 5) (fld word 5 5) (fld word 22 1) (fld word 30 1) _ = _
    rw [hrd, hrn, hsz, hq]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    rcases bit1_cases sz with rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
      simp (config := {{ decide := true }}) only [
        {dec_fn}, recipModelFor, IntegerReciprocalVector.model, dataSize,
        BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat,
        BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
  · by_cases hs : (sz == 1#1) = true
    · simp only [recipModelFor, recipProg, hs, ↓reduceIte]; rfl
    · simp only [recipModelFor, recipProg, hs, Bool.false_eq_true, ↓reduceIte]
      exact IntegerReciprocalVector.model_run (real := real) {sqrt} (q == 1#1)
        ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ _ (hRdy.preparedConfig ready _ [])
""")

mr_mod = wrap_c6(f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithDotKernel
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorArithmetic` SMMLA/UMMLA/USMMLA/URECPE/URSQRTE (5 forms; ported D937 / D969)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithDotKernel
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithMatRecipForms

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hSVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
variable [hRT : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.RangeTransfer.Facts]

{"".join(mr_forms)}

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithMatRecipForms
""")
open("IsaWitness/ModelIface/Decode/FormsStep/VectorArithMatRecipForms.lean", "w").write(mr_mod)
print("Generated VectorArithDotForms (7 forms) and VectorArithMatRecipForms (5 forms)")
