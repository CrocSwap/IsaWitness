/- SPDX-License-Identifier: Apache-2.0 -/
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
      else EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ())) s) :=
          by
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
theorem step_smmla {real : Type} [Sail.SailReal real]
    (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.smmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.smmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla
      = Form.value
      Form.smmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.smmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla)
        r) [.bInt .SEE]
        (mmProg bti [4846, 4847] false false
          ⟨rd.toNat, rd.isLt⟩ ⟨rm.toNat, rm.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 11 < segs.length := by change 11 < 16; decide
  let arm := segs[11].get ⟨12, by change 12 < 34; decide⟩
  have hp : word &&& 0xFFE0FC00#32 = 0x4E80A400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 11 hseg none 857 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 11 1 = 0#1 := sliceOfMask (lo := 11) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_smmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 16 5) (fld word 29 1)
    { s with regs := Register.SEE.set 857 s.regs } =
    (mmProg bti [4846, 4847] false false
      ⟨rd.toNat, rd.isLt⟩ ⟨rm.toNat, rm.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run
      { s with regs := Register.SEE.set 857 s.regs }
  rw [hrd, hrn, hop, hrm, hu]
  have hbti' : featureAt ({ s with regs := Register.SEE.set 857 s.regs }).regs .FEAT_BTI = bti :=
      hbti
  have hcfg : ReadyBtiStep.ExecutionConfig ({ s with regs := Register.SEE.set 857 s.regs }).regs :=
    hRdy.preparedConfig ready (Form.seeIndex
      Form.smmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla) []
  rw [mmProg_run bti [4846, 4847] false false _ _ _ _ hbti' hcfg]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  cases hf : featureAt ({ s with regs := Register.SEE.set 857 s.regs }).regs .FEAT_I8MM <;>
    simp (config := { decide := true }) only [
      decode_smmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla,
          HaveInt8MatMulExt, hEodM.feature_run, hf,
      MatrixMultiplyAccumulate.model,
      BitVec.reduceBEq, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq,
      ↓reduceIte, nat, bind, EStateM.bind, pure, EStateM.pure, occLabel_run,
      PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
      EStateM.get, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil] <;> rfl
theorem step_ummla {real : Type} [Sail.SailReal real]
    (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.ummla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.ummla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla
      = Form.value
      Form.ummla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.ummla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla)
        r) [.bInt .SEE]
        (mmProg bti [4848, 4849] true true
          ⟨rd.toNat, rd.isLt⟩ ⟨rm.toNat, rm.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 11 < segs.length := by change 11 < 16; decide
  let arm := segs[11].get ⟨13, by change 13 < 34; decide⟩
  have hp : word &&& 0xFFE0FC00#32 = 0x6E80A400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 11 hseg none 858 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 11 1 = 0#1 := sliceOfMask (lo := 11) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_ummla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 16 5) (fld word 29 1)
    { s with regs := Register.SEE.set 858 s.regs } =
    (mmProg bti [4848, 4849] true true
      ⟨rd.toNat, rd.isLt⟩ ⟨rm.toNat, rm.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run
      { s with regs := Register.SEE.set 858 s.regs }
  rw [hrd, hrn, hop, hrm, hu]
  have hbti' : featureAt ({ s with regs := Register.SEE.set 858 s.regs }).regs .FEAT_BTI = bti :=
      hbti
  have hcfg : ReadyBtiStep.ExecutionConfig ({ s with regs := Register.SEE.set 858 s.regs }).regs :=
    hRdy.preparedConfig ready (Form.seeIndex
      Form.ummla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla) []
  rw [mmProg_run bti [4848, 4849] true true _ _ _ _ hbti' hcfg]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  cases hf : featureAt ({ s with regs := Register.SEE.set 858 s.regs }).regs .FEAT_I8MM <;>
    simp (config := { decide := true }) only [
      decode_ummla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla,
          HaveInt8MatMulExt, hEodM.feature_run, hf,
      MatrixMultiplyAccumulate.model,
      BitVec.reduceBEq, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq,
      ↓reduceIte, nat, bind, EStateM.bind, pure, EStateM.pure, occLabel_run,
      PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
      EStateM.get, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil] <;> rfl
theorem step_usmmla {real : Type} [Sail.SailReal real]
    (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.usmmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.usmmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla
      = Form.value
      Form.usmmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.usmmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla)
        r) [.bInt .SEE]
        (mmProg bti [4850, 4851] true false
          ⟨rd.toNat, rd.isLt⟩ ⟨rm.toNat, rm.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 11 < segs.length := by change 11 < 16; decide
  let arm := segs[11].get ⟨14, by change 14 < 34; decide⟩
  have hp : word &&& 0xFFE0FC00#32 = 0x4E80AC00#32 := pinned
  have hroute := decodeCertified (real := real) pc s 11 hseg none 859 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 11 1 = 1#1 := sliceOfMask (lo := 11) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_usmmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 16 5) (fld word 29 1)
    { s with regs := Register.SEE.set 859 s.regs } =
    (mmProg bti [4850, 4851] true false
      ⟨rd.toNat, rd.isLt⟩ ⟨rm.toNat, rm.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run
      { s with regs := Register.SEE.set 859 s.regs }
  rw [hrd, hrn, hop, hrm, hu]
  have hbti' : featureAt ({ s with regs := Register.SEE.set 859 s.regs }).regs .FEAT_BTI = bti :=
      hbti
  have hcfg : ReadyBtiStep.ExecutionConfig ({ s with regs := Register.SEE.set 859 s.regs }).regs :=
    hRdy.preparedConfig ready (Form.seeIndex
      Form.usmmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla) []
  rw [mmProg_run bti [4850, 4851] true false _ _ _ _ hbti' hcfg]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  cases hf : featureAt ({ s with regs := Register.SEE.set 859 s.regs }).regs .FEAT_I8MM <;>
    simp (config := { decide := true }) only [
      decode_usmmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla,
          HaveInt8MatMulExt, hEodM.feature_run, hf,
      MatrixMultiplyAccumulate.model,
      BitVec.reduceBEq, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq,
      ↓reduceIte, nat, bind, EStateM.bind, pure, EStateM.pure, occLabel_run,
      PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
      EStateM.get, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil] <;> rfl
theorem step_urecpe {real : Type} [Sail.SailReal real]
    (q sz : BitVec 1) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.urecpe_advsimd_aarch64_instrs_vector_arithmetic_unary_special_recip_int s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.urecpe_advsimd_aarch64_instrs_vector_arithmetic_unary_special_recip_int
      = Form.value
      Form.urecpe_advsimd_aarch64_instrs_vector_arithmetic_unary_special_recip_int)
    (hq : fld word 30 1 = q) (hsz : fld word 22 1 = sz)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.urecpe_advsimd_aarch64_instrs_vector_arithmetic_unary_special_recip_int)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (recipProg false sz q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep (m := recipModelFor (real := real) false sz q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat,
      rn.isLt⟩)
    ready hbti ?_ ?_
  · let segs := blocks (real := real) pc word
    have hseg : 14 < segs.length := by change 14 < 16; decide
    let arm := segs[14].get ⟨30, by change 30 < 36; decide⟩
    have hp : word &&& 0xBFBFFC00#32 = 0x0EA1C800#32 := pinned
    have hroute := decodeCertified (real := real) pc s 14 hseg none 1023 arm hp
      (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
      (by decide +kernel) rfl
    rw [hroute]
    change decode_urecpe_advsimd_aarch64_instrs_vector_arithmetic_unary_special_recip_int (real :=
        real)
      (fld word 0 5) (fld word 5 5) (fld word 22 1) (fld word 30 1) _ = _
    rw [hrd, hrn, hsz, hq]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    rcases bit1_cases sz with rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
      simp (config := { decide := true }) only [
        decode_urecpe_advsimd_aarch64_instrs_vector_arithmetic_unary_special_recip_int,
            recipModelFor, IntegerReciprocalVector.model, dataSize,
        BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat,
        BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
  · by_cases hs : (sz == 1#1) = true
    · simp only [recipModelFor, recipProg, hs, ↓reduceIte]; rfl
    · simp only [recipModelFor, recipProg, hs, Bool.false_eq_true, ↓reduceIte]
      exact IntegerReciprocalVector.model_run (real := real) false (q == 1#1)
        ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ _ (hRdy.preparedConfig ready _ [])
theorem step_ursqrte {real : Type} [Sail.SailReal real]
    (q sz : BitVec 1) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.ursqrte_advsimd_aarch64_instrs_vector_arithmetic_unary_special_sqrt_est_int s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.ursqrte_advsimd_aarch64_instrs_vector_arithmetic_unary_special_sqrt_est_int
      = Form.value
      Form.ursqrte_advsimd_aarch64_instrs_vector_arithmetic_unary_special_sqrt_est_int)
    (hq : fld word 30 1 = q) (hsz : fld word 22 1 = sz)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.ursqrte_advsimd_aarch64_instrs_vector_arithmetic_unary_special_sqrt_est_int)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (recipProg true sz q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep (m := recipModelFor (real := real) true sz q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat,
      rn.isLt⟩)
    ready hbti ?_ ?_
  · let segs := blocks (real := real) pc word
    have hseg : 14 < segs.length := by change 14 < 16; decide
    let arm := segs[14].get ⟨31, by change 31 < 36; decide⟩
    have hp : word &&& 0xBFBFFC00#32 = 0x2EA1C800#32 := pinned
    have hroute := decodeCertified (real := real) pc s 14 hseg none 1024 arm hp
      (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
      (by decide +kernel) rfl
    rw [hroute]
    change decode_ursqrte_advsimd_aarch64_instrs_vector_arithmetic_unary_special_sqrt_est_int
        (real := real)
      (fld word 0 5) (fld word 5 5) (fld word 22 1) (fld word 30 1) _ = _
    rw [hrd, hrn, hsz, hq]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    rcases bit1_cases sz with rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
      simp (config := { decide := true }) only [
        decode_ursqrte_advsimd_aarch64_instrs_vector_arithmetic_unary_special_sqrt_est_int,
            recipModelFor, IntegerReciprocalVector.model, dataSize,
        BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat,
        BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
  · by_cases hs : (sz == 1#1) = true
    · simp only [recipModelFor, recipProg, hs, ↓reduceIte]; rfl
    · simp only [recipModelFor, recipProg, hs, Bool.false_eq_true, ↓reduceIte]
      exact IntegerReciprocalVector.model_run (real := real) true (q == 1#1)
        ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ _ (hRdy.preparedConfig ready _ [])


end IsaWitness.ModelIface.Decode.FormsStep.VectorArithMatRecipForms
