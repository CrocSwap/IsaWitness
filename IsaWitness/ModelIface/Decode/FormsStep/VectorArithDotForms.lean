/- SPDX-License-Identifier: Apache-2.0 -/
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
          EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => DotProduct.model source wide signed d n
              m) s
        else EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ())) s
      else EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ())) s) :=
          by
  have reject : (EodCases.eodW bti (.raise (fun _ => .Error_Undefined ()))).run s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ())) s :=
    (hEod.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0 rfl).symm
  have accept : (EodCases.eodW bti (DotProduct.program source wide signed d n m)).run s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => DotProduct.model source wide signed d n m)
          s :=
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
      else EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ())) s) :=
          by
  have reject : (EodCases.eodW bti (.raise (fun _ => .Error_Undefined ()))).run s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ())) s :=
    (hEod.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0 rfl).symm
  have accept : (EodCases.eodW bti (VectorResult.prog [src.site] d (MixedDotProduct.value src wide
      d n m))).run s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => MixedDotProduct.model src wide d n m) s :=
    (hEod.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0
      (hVR.result_run (VectorArithDotKernel.dataSize_legal wide) (MixedDotProduct.model_run src
          wide d n m) s cfg)).symm
  cases hf : featureAt s.regs .FEAT_I8MM <;>
    simp only [mixedDotProg, hf, testRegs, Prog.run, bind, EStateM.bind, get, getThe,
      MonadStateOf.get, EStateM.get, Bool.false_eq_true, ↓reduceIte, reject, accept]
theorem step_sdot_vec {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.sdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.sdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp
      = Form.value
      Form.sdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.sdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp)
        r) [.bInt .SEE]
        (dotProg bti .uniform (q == 1#1) true
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ size)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 9 < segs.length := by change 9 < 16; decide
  let arm := segs[9].get ⟨35, by change 35 < 36; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x0E009400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 9 hseg none 783 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_sdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp
    (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1)
    { s with regs := Register.SEE.set 783 s.regs } =
    (dotProg bti .uniform (q == 1#1) true
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ size).run
      { s with regs := Register.SEE.set 783 s.regs }
  rw [hrd, hrn, hrm, hsz, hu, hq]
  have hbti' : featureAt ({ s with regs := Register.SEE.set 783 s.regs }).regs .FEAT_BTI = bti :=
      hbti
  have hcfg : ReadyBtiStep.ExecutionConfig ({ s with regs := Register.SEE.set 783 s.regs }).regs :=
    hRdy.preparedConfig ready 783 []
  rw [dotProg_run bti .uniform (q == 1#1) true _ _ _ size _ hbti' hcfg]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  cases hf : featureAt ({ s with regs := Register.SEE.set 783 s.regs }).regs .FEAT_DotProd <;>
    rcases bit2_cases size with rfl | rfl | rfl | rfl <;>
    rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_sdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp,
          HaveDOTPExt, hEodM.feature_run, hf,
      DotProduct.model, DotProduct.lanes, DotProduct.Source.width, dataSize,
      BitVec.reduceBEq, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq,
      ↓reduceIte, nat, bind, EStateM.bind] <;> rfl
theorem step_udot_vec {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.udot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.udot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp
      = Form.value
      Form.udot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.udot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp)
        r) [.bInt .SEE]
        (dotProg bti .uniform (q == 1#1) false
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ size)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 10 < segs.length := by change 10 < 16; decide
  let arm := segs[10].get ⟨0, by change 0 < 43; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x2E009400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 10 hseg none 784 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_udot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp
    (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1)
    { s with regs := Register.SEE.set 784 s.regs } =
    (dotProg bti .uniform (q == 1#1) false
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ size).run
      { s with regs := Register.SEE.set 784 s.regs }
  rw [hrd, hrn, hrm, hsz, hu, hq]
  have hbti' : featureAt ({ s with regs := Register.SEE.set 784 s.regs }).regs .FEAT_BTI = bti :=
      hbti
  have hcfg : ReadyBtiStep.ExecutionConfig ({ s with regs := Register.SEE.set 784 s.regs }).regs :=
    hRdy.preparedConfig ready 784 []
  rw [dotProg_run bti .uniform (q == 1#1) false _ _ _ size _ hbti' hcfg]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  cases hf : featureAt ({ s with regs := Register.SEE.set 784 s.regs }).regs .FEAT_DotProd <;>
    rcases bit2_cases size with rfl | rfl | rfl | rfl <;>
    rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_udot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp,
          HaveDOTPExt, hEodM.feature_run, hf,
      DotProduct.model, DotProduct.lanes, DotProduct.Source.width, dataSize,
      BitVec.reduceBEq, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq,
      ↓reduceIte, nat, bind, EStateM.bind] <;> rfl
theorem step_sdot_elt {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (l m : BitVec 1) (rm : BitVec 4)
    (h : BitVec 1) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.sdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.sdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp
      = Form.value
      Form.sdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hl : fld word 21 1 = l) (hm : fld word 20 1 = m)
    (hrm : fld word 16 4 = rm) (hh : fld word 11 1 = h)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.sdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp)
        r) [.bInt .SEE]
        (dotProg bti (.indexed ⟨(h +++ l).toNat, by omega⟩) (q == 1#1) true
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨(m +++ rm).toNat, by omega⟩ size)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 10 < segs.length := by change 10 < 16; decide
  let arm := segs[10].get ⟨1, by change 1 < 43; decide⟩
  have hp : word &&& 0xBF00F400#32 = 0x0F00E000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 10 hseg none 785 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_sdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 16 4) (fld word 20 1) (fld word 21 1)
        (fld word 22 2) (fld word 29 1) (fld word 30 1)
    { s with regs := Register.SEE.set 785 s.regs } =
    (dotProg bti (.indexed ⟨(h +++ l).toNat, by omega⟩) (q == 1#1) true
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨(m +++ rm).toNat, by omega⟩ size).run
      { s with regs := Register.SEE.set 785 s.regs }
  rw [hrd, hrn, hh, hrm, hm, hl, hsz, hu, hq]
  have hbti' : featureAt ({ s with regs := Register.SEE.set 785 s.regs }).regs .FEAT_BTI = bti :=
      hbti
  have hcfg : ReadyBtiStep.ExecutionConfig ({ s with regs := Register.SEE.set 785 s.regs }).regs :=
    hRdy.preparedConfig ready 785 []
  rw [dotProg_run bti (.indexed ⟨(h +++ l).toNat, by omega⟩) (q == 1#1) true _ _ _ size _ hbti'
      hcfg]
  have nat (r : Nat) : Sail.Int.toNatChecked (r : Int) = r := by simp
  cases hf : featureAt ({ s with regs := Register.SEE.set 785 s.regs }).regs .FEAT_DotProd <;>
    rcases bit2_cases size with rfl | rfl | rfl | rfl <;>
    rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_sdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp, HaveDOTPExt,
          hEodM.feature_run, hf,
      DotProduct.model, DotProduct.lanes, DotProduct.Source.width, dataSize,
      BitVec.reduceBEq, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq,
      ↓reduceIte, nat, bind, EStateM.bind] <;> rfl
theorem step_udot_elt {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (l m : BitVec 1) (rm : BitVec 4)
    (h : BitVec 1) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.udot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.udot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp
      = Form.value
      Form.udot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hl : fld word 21 1 = l) (hm : fld word 20 1 = m)
    (hrm : fld word 16 4 = rm) (hh : fld word 11 1 = h)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.udot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp)
        r) [.bInt .SEE]
        (dotProg bti (.indexed ⟨(h +++ l).toNat, by omega⟩) (q == 1#1) false
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨(m +++ rm).toNat, by omega⟩ size)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 10 < segs.length := by change 10 < 16; decide
  let arm := segs[10].get ⟨2, by change 2 < 43; decide⟩
  have hp : word &&& 0xBF00F400#32 = 0x2F00E000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 10 hseg none 786 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_udot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 16 4) (fld word 20 1) (fld word 21 1)
        (fld word 22 2) (fld word 29 1) (fld word 30 1)
    { s with regs := Register.SEE.set 786 s.regs } =
    (dotProg bti (.indexed ⟨(h +++ l).toNat, by omega⟩) (q == 1#1) false
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨(m +++ rm).toNat, by omega⟩ size).run
      { s with regs := Register.SEE.set 786 s.regs }
  rw [hrd, hrn, hh, hrm, hm, hl, hsz, hu, hq]
  have hbti' : featureAt ({ s with regs := Register.SEE.set 786 s.regs }).regs .FEAT_BTI = bti :=
      hbti
  have hcfg : ReadyBtiStep.ExecutionConfig ({ s with regs := Register.SEE.set 786 s.regs }).regs :=
    hRdy.preparedConfig ready 786 []
  rw [dotProg_run bti (.indexed ⟨(h +++ l).toNat, by omega⟩) (q == 1#1) false _ _ _ size _ hbti'
      hcfg]
  have nat (r : Nat) : Sail.Int.toNatChecked (r : Int) = r := by simp
  cases hf : featureAt ({ s with regs := Register.SEE.set 786 s.regs }).regs .FEAT_DotProd <;>
    rcases bit2_cases size with rfl | rfl | rfl | rfl <;>
    rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_udot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp, HaveDOTPExt,
          hEodM.feature_run, hf,
      DotProduct.model, DotProduct.lanes, DotProduct.Source.width, dataSize,
      BitVec.reduceBEq, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq,
      ↓reduceIte, nat, bind, EStateM.bind] <;> rfl
theorem step_sudot_elt {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (l m : BitVec 1) (rm : BitVec 4)
    (h : BitVec 1) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.sudot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.sudot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp
      = Form.value
      Form.sudot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp)
    (hq : fld word 30 1 = q) (hl : fld word 21 1 = l) (hm : fld word 20 1 = m)
    (hrm : fld word 16 4 = rm) (hh : fld word 11 1 = h)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.sudot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp)
        r) [.bInt .SEE]
        (mixedDotProg bti (MixedDotProduct.Source.indexed false ⟨(h +++ l).toNat, by omega⟩) (q ==
            1#1)
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨(m +++ rm).toNat, by omega⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 14 < segs.length := by change 14 < 16; decide
  let arm := segs[14].get ⟨19, by change 19 < 36; decide⟩
  have hp : word &&& 0xBFC0F400#32 = 0x0F00F000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 14 hseg none 993 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hus : fld word 23 1 = 0#1 := sliceOfMask (lo := 23) (len := 1) hp (by decide)
  change decode_sudot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 16 4) (fld word 20 1) (fld word 21 1)
        (fld word 23 1) (fld word 30 1)
    { s with regs := Register.SEE.set 993 s.regs } =
    (mixedDotProg bti (MixedDotProduct.Source.indexed false ⟨(h +++ l).toNat, by omega⟩) (q == 1#1)
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨(m +++ rm).toNat, by omega⟩).run
      { s with regs := Register.SEE.set 993 s.regs }
  rw [hrd, hrn, hh, hrm, hm, hl, hus, hq]
  have hbti' : featureAt ({ s with regs := Register.SEE.set 993 s.regs }).regs .FEAT_BTI = bti :=
      hbti
  have hcfg : ReadyBtiStep.ExecutionConfig ({ s with regs := Register.SEE.set 993 s.regs }).regs :=
    hRdy.preparedConfig ready 993 []
  rw [mixedDotProg_run bti (MixedDotProduct.Source.indexed false ⟨(h +++ l).toNat, by omega⟩) (q
      == 1#1) _ _ _ _ hbti' hcfg]
  have nat (r : Nat) : Sail.Int.toNatChecked (r : Int) = r := by simp
  cases hf : featureAt ({ s with regs := Register.SEE.set 993 s.regs }).regs .FEAT_I8MM <;>
    rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_sudot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp,
          HaveInt8MatMulExt, hEodM.feature_run, hf,
      MixedDotProduct.model, DotProduct.lanes, dataSize,
      BitVec.reduceBEq, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq,
      ↓reduceIte, nat, bind, EStateM.bind] <;> rfl
theorem step_usdot_elt {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (l m : BitVec 1) (rm : BitVec 4)
    (h : BitVec 1) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.usdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.usdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp
      = Form.value
      Form.usdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp)
    (hq : fld word 30 1 = q) (hl : fld word 21 1 = l) (hm : fld word 20 1 = m)
    (hrm : fld word 16 4 = rm) (hh : fld word 11 1 = h)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.usdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp)
        r) [.bInt .SEE]
        (mixedDotProg bti (MixedDotProduct.Source.indexed true ⟨(h +++ l).toNat, by omega⟩) (q ==
            1#1)
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨(m +++ rm).toNat, by omega⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 14 < segs.length := by change 14 < 16; decide
  let arm := segs[14].get ⟨20, by change 20 < 36; decide⟩
  have hp : word &&& 0xBFC0F400#32 = 0x0F80F000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 14 hseg none 994 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hus : fld word 23 1 = 1#1 := sliceOfMask (lo := 23) (len := 1) hp (by decide)
  change decode_usdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 16 4) (fld word 20 1) (fld word 21 1)
        (fld word 23 1) (fld word 30 1)
    { s with regs := Register.SEE.set 994 s.regs } =
    (mixedDotProg bti (MixedDotProduct.Source.indexed true ⟨(h +++ l).toNat, by omega⟩) (q == 1#1)
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨(m +++ rm).toNat, by omega⟩).run
      { s with regs := Register.SEE.set 994 s.regs }
  rw [hrd, hrn, hh, hrm, hm, hl, hus, hq]
  have hbti' : featureAt ({ s with regs := Register.SEE.set 994 s.regs }).regs .FEAT_BTI = bti :=
      hbti
  have hcfg : ReadyBtiStep.ExecutionConfig ({ s with regs := Register.SEE.set 994 s.regs }).regs :=
    hRdy.preparedConfig ready 994 []
  rw [mixedDotProg_run bti (MixedDotProduct.Source.indexed true ⟨(h +++ l).toNat, by omega⟩) (q ==
      1#1) _ _ _ _ hbti' hcfg]
  have nat (r : Nat) : Sail.Int.toNatChecked (r : Int) = r := by simp
  cases hf : featureAt ({ s with regs := Register.SEE.set 994 s.regs }).regs .FEAT_I8MM <;>
    rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_usdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp,
          HaveInt8MatMulExt, hEodM.feature_run, hf,
      MixedDotProduct.model, DotProduct.lanes, dataSize,
      BitVec.reduceBEq, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq,
      ↓reduceIte, nat, bind, EStateM.bind] <;> rfl
theorem step_usdot_vec {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.usdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_usdot s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.usdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_usdot
      = Form.value
      Form.usdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_usdot)
    (hq : fld word 30 1 = q) (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.usdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_usdot)
        r) [.bInt .SEE]
        (mixedDotProg bti .uniform (q == 1#1)
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 14 < segs.length := by change 14 < 16; decide
  let arm := segs[14].get ⟨32, by change 32 < 36; decide⟩
  have hp : word &&& 0xBFE0FC00#32 = 0x0E809C00#32 := pinned
  have hroute := decodeCertified (real := real) pc s 14 hseg none 1025 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  change decode_usdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_usdot
    (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 30 1)
    { s with regs := Register.SEE.set 1025 s.regs } =
    (mixedDotProg bti .uniform (q == 1#1)
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩).run
      { s with regs := Register.SEE.set 1025 s.regs }
  rw [hrd, hrn, hrm, hq]
  have hbti' : featureAt ({ s with regs := Register.SEE.set 1025 s.regs }).regs .FEAT_BTI = bti :=
      hbti
  have hcfg : ReadyBtiStep.ExecutionConfig ({ s with regs := Register.SEE.set 1025 s.regs }).regs :=
    hRdy.preparedConfig ready 1025 []
  rw [mixedDotProg_run bti .uniform (q == 1#1) _ _ _ _ hbti' hcfg]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  cases hf : featureAt ({ s with regs := Register.SEE.set 1025 s.regs }).regs .FEAT_I8MM <;>
    rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_usdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_usdot,
          HaveInt8MatMulExt, hEodM.feature_run, hf,
      MixedDotProduct.model, DotProduct.lanes, dataSize,
      BitVec.reduceBEq, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq,
      ↓reduceIte, nat, bind, EStateM.bind] <;> rfl


end IsaWitness.ModelIface.Decode.FormsStep.VectorArithDotForms
