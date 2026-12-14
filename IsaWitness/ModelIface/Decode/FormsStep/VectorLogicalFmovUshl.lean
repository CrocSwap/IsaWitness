/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogicalImm
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduce
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithResize
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithDotKernel
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorLogical` FMOV immediate (2 forms) + `VectorArithmetic` USHL vector (1 form)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogicalImm
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduce
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithResize
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithDotKernel
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorLogicalFmovUshl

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

-- 1. VectorLogical FMOV immediate (FmovHalf + FmovFull)
def halfLane (imm8 : BitVec 8) : BitVec 16 :=
  let sign := BitVec.setWidth 1 (BitVec.join1 [BitVec.access imm8 7])
  let exponent := BitVec.setWidth 1 (BitVec.join1 [BitVec.access imm8 6])
  (((sign +++ ~~~exponent) +++ BitVec.replicateBits exponent 2) +++ Sail.BitVec.extractLsb imm8 5
      0) +++ 0#6

def halfBits (wide : Bool) (imm8 : BitVec 8) : BitVec (dataSize wide) :=
  Sail.BitVec.castWidth (BitVec.replicateBits (halfLane imm8) (dataSize wide / 16))

def writeImm (wide : Bool) (d : Fin 32) (bits : BitVec (dataSize wide)) : Prog :=
  checkAdvSimd (SimdReg.writeV d (fun _ => bits))

def fmovReserved (op q : BitVec 1) : Bool := (op == 1#1) && (q == 0#1)

private theorem writeImm_run (wide : Bool) (d : Fin 32) (bits : BitVec (dataSize wide)) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    execute_aarch64_instrs_vector_fp16_movi (dataSize wide) bits d.val s = (writeImm wide d
        bits).run s := by
  rw [writeImm, ← hSA.checkAdvSimd_run _ s cfg.el0 cfg.noAArch32Above cfg.aa64el0]
  unfold execute_aarch64_instrs_vector_fp16_movi CheckFPAdvSIMDEnabled64
  cases h : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [Bind.bind, EStateM.bind, h]
  | ok v t =>
    have same := checkAdvSimd_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 h
    have ready : ReadyBtiStep.ExecutionConfig t.regs := by rwa [same]
    simp only [Bind.bind, EStateM.bind, h, Sail.BitVec.castWidth_eq]
    exact hSVS.writeV_run d (VectorArithDotKernel.dataSize_legal wide) (fun _ => bits) t ready

def halfProgram (bti wide : Bool) (d : Fin 32) (imm : BitVec 8) : Prog :=
  testRegs (fun r => featureAt r .FEAT_FP16)
    (EodCases.eodW bti (writeImm wide d (halfBits wide imm)))
    (EodCases.eodW bti (.raise (fun _ => .Error_Undefined ())))

theorem step_fmov_half {real : Type} [Sail.SailReal real]
    (q a b c dBit e f g h : BitVec 1) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.fmov_advsimd_aarch64_instrs_vector_fp16_movi s)
    (hfloor : (339 : Int) ≤ Register.SEE.get s.regs)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.fmov_advsimd_aarch64_instrs_vector_fp16_movi
      = Form.value
      Form.fmov_advsimd_aarch64_instrs_vector_fp16_movi)
    (hq : fld word 30 1 = q) (ha : fld word 18 1 = a) (hb : fld word 17 1 = b)
    (hc : fld word 16 1 = c) (hd : fld word 9 1 = dBit) (he : fld word 8 1 = e)
    (hf : fld word 7 1 = f) (hg : fld word 6 1 = g) (hh : fld word 5 1 = h)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.fmov_advsimd_aarch64_instrs_vector_fp16_movi)
        r) [.bInt .SEE]
        (halfProgram bti (q == 1#1) ⟨rd.toNat, rd.isLt⟩
          (a +++ b +++ c +++ dBit +++ e +++ f +++ g +++ h))).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 6 < segs.length := by change 6 < 16; decide
  let arm := segs[6].get ⟨30, by change 30 < 35; decide⟩
  have hp : word &&& 0xBFF8FC00#32 = 0x0F00FC00#32 := pinned
  have hroute := decodeCertified (real := real) pc s 6 hseg (some 339) 405 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h; exact hfloor) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  change decode_fmov_advsimd_aarch64_instrs_vector_fp16_movi
    (fld word 0 5) (fld word 5 1) (fld word 6 1) (fld word 7 1) (fld word 8 1) (fld word 9 1)
    (fld word 16 1) (fld word 17 1) (fld word 18 1) (fld word 30 1)
    { s with regs := Register.SEE.set 405 s.regs } =
    (halfProgram bti (q == 1#1) ⟨rd.toNat, rd.isLt⟩
      (a +++ b +++ c +++ dBit +++ e +++ f +++ g +++ h)).run
      { s with regs := Register.SEE.set 405 s.regs }
  rw [hrd, hh, hg, hf, he, hd, hc, hb, ha, hq]
  have hbti' : featureAt ({ s with regs := Register.SEE.set 405 s.regs }).regs .FEAT_BTI = bti :=
      hbti
  have hcfg : ReadyBtiStep.ExecutionConfig ({ s with regs := Register.SEE.set 405 s.regs }).regs :=
    hRdy.preparedConfig ready 405 []
  have hacc : (EodCases.eodW bti (writeImm (q == 1#1) ⟨rd.toNat, rd.isLt⟩
      (halfBits (q == 1#1) (a +++ b +++ c +++ dBit +++ e +++ f +++ g +++ h)))).run
      { s with regs := Register.SEE.set 405 s.regs } =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => execute_aarch64_instrs_vector_fp16_movi (dataSize (q == 1#1))
          (halfBits (q == 1#1) (a +++ b +++ c +++ dBit +++ e +++ f +++ g +++ h)) rd.toNat)
      { s with regs := Register.SEE.set 405 s.regs } :=
    (hEod.eod_bind bti _ _ _ hbti' hcfg.aarch64 hcfg.aa64el0
      (writeImm_run (q == 1#1) ⟨rd.toNat, rd.isLt⟩ _ _ hcfg)).symm
  have hrej : (EodCases.eodW bti (.raise (fun _ => .Error_Undefined ()))).run
      { s with regs := Register.SEE.set 405 s.regs } =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ()))
      { s with regs := Register.SEE.set 405 s.regs } :=
    (hEod.eod_bind bti _ _ _ hbti' hcfg.aarch64 hcfg.aa64el0 rfl).symm
  cases hfp : featureAt ({ s with regs := Register.SEE.set 405 s.regs }).regs .FEAT_FP16 <;>
    simp only [halfProgram, testRegs, Prog.run, bind, EStateM.bind, get, getThe,
      MonadStateOf.get, EStateM.get, hfp, Bool.false_eq_true, ↓reduceIte, hacc, hrej]
  · unfold decode_fmov_advsimd_aarch64_instrs_vector_fp16_movi
    simp only [HaveFP16Ext, hEodM.feature_run, hfp, Bool.not_false, ↓reduceIte,
      Bind.bind, EStateM.bind, pure, EStateM.pure]
  · unfold decode_fmov_advsimd_aarch64_instrs_vector_fp16_movi
    simp only [HaveFP16Ext, hEodM.feature_run, hfp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Bind.bind, EStateM.bind, pure, EStateM.pure]
    rcases bit1_cases q with rfl | rfl <;> rfl

def fullProgram (bti : Bool) (op q : BitVec 1) (d : Fin 32) (imm : BitVec 8) : Prog :=
  .bump 4285 <|
    if fmovReserved op q then EodCases.eodW bti (.raise (fun _ => .Error_Undefined ()))
    else BtiStep.bumps expansionSites (EodCases.eodW bti
      (writeImm (q == 1#1) d (repeatImm (q == 1#1) (expanded op 15#4 imm))))

private theorem expand15_run (op : BitVec 1) (imm8 : BitVec 8) (s : State)
    (nrw : s.regs.PSTATE.nRW = 0#1) (aa : featureAt s.regs .FEAT_AA64EL0 = true) :
    AdvSIMDExpandImm op 15#4 imm8 s =
      .ok (expanded op 15#4 imm8) (BtiStep.bumpsState expansionSites s) := by
  have hregs : (BtiStep.bumpsState expansionSites s).regs = s.regs := rfl
  have hua : UsingAArch32 () (BtiStep.bumpsState expansionSites s) =
      .ok false (BtiStep.bumpsState expansionSites s) :=
    hEodM.usingAArch32_run _ (by rw [hregs]; exact nrw) (by rw [hregs]; exact aa)
  simp only [expansionSites, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil] at hua ⊢
  unfold AdvSIMDExpandImm expanded expandValue
  simp only [bind, EStateM.bind, occLabel_run, PreSail.undefined_bitvector_at, PreSail.chooseAt,
    get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure]
  rcases bit1_cases op with rfl | rfl <;>
    simp (config := { decide := true }) only [hua, BitVec.reduceBEq, Bool.and_true, Bool.and_false,
      Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind, pure,
      EStateM.pure] <;> rfl

def fmovEarlierGuard : Guard :=
  .both (.slice 31 1 0#1) (.both (.slice 19 11 480#11) (.slice 10 3 5#3))

theorem step_fmov_imm {real : Type} [Sail.SailReal real]
    (q op a b c dBit e f g h : BitVec 1) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.fmov_advsimd_aarch64_instrs_vector_logical s)
    (hfloor : (84 : Int) ≤ Register.SEE.get s.regs)
    (hrej : Rejects word [fmovEarlierGuard])
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.fmov_advsimd_aarch64_instrs_vector_logical
      = Form.value
      Form.fmov_advsimd_aarch64_instrs_vector_logical)
    (hq : fld word 30 1 = q) (hop : fld word 29 1 = op)
    (ha : fld word 18 1 = a) (hb : fld word 17 1 = b)
    (hc : fld word 16 1 = c) (hd : fld word 9 1 = dBit) (he : fld word 8 1 = e)
    (hf : fld word 7 1 = f) (hg : fld word 6 1 = g) (hh : fld word 5 1 = h)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.fmov_advsimd_aarch64_instrs_vector_logical)
        r) [.bInt .SEE]
        (fullProgram bti op q ⟨rd.toNat, rd.isLt⟩
          (a +++ b +++ c +++ dBit +++ e +++ f +++ g +++ h))).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 6 < segs.length := by change 6 < 16; decide
  let arm := segs[6].get ⟨31, by change 31 < 35; decide⟩
  have hp : word &&& 0x9FF8FC00#32 = 0x0F00F400#32 := pinned
  have hroute := decodeCertifiedWith (real := real) pc s 6 hseg (some 84) 406 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h; exact hfloor) ready.seeLt
    [fmovEarlierGuard] hrej (by decide +kernel) rfl
  rw [hroute]
  have hcm : fld word 12 4 = 15#4 := sliceOfMask (lo := 12) (len := 4) hp (by decide)
  change decode_fmov_advsimd_aarch64_instrs_vector_logical
    (fld word 0 5) (fld word 5 1) (fld word 6 1) (fld word 7 1) (fld word 8 1) (fld word 9 1)
    (fld word 12 4) (fld word 16 1) (fld word 17 1) (fld word 18 1) (fld word 29 1) (fld word 30 1)
    { s with regs := Register.SEE.set 406 s.regs } =
    (fullProgram bti op q ⟨rd.toNat, rd.isLt⟩
      (a +++ b +++ c +++ dBit +++ e +++ f +++ g +++ h)).run
      { s with regs := Register.SEE.set 406 s.regs }
  rw [hrd, hh, hg, hf, he, hd, hcm, hc, hb, ha, hop, hq]
  let t0 := bumpState 4285 { s with regs := Register.SEE.set 406 s.regs }
  have hcfg0 : ReadyBtiStep.ExecutionConfig t0.regs := hRdy.preparedConfig ready 406 [4285]
  have hbti0 : featureAt t0.regs .FEAT_BTI = bti := hbti
  let t1 := BtiStep.bumpsState expansionSites t0
  have hregs1 : t1.regs = t0.regs := bumpsState_regs expansionSites t0
  have hcfg1 : ReadyBtiStep.ExecutionConfig t1.regs := by rwa [hregs1]
  have hbti1 : featureAt t1.regs .FEAT_BTI = bti := by rwa [hregs1]
  have hexp0 : AdvSIMDExpandImm 0#1 15#4 (a +++ b +++ c +++ dBit +++ e +++ f +++ g +++ h) t0 =
      .ok (expanded 0#1 15#4 (a +++ b +++ c +++ dBit +++ e +++ f +++ g +++ h)) t1 :=
    expand15_run 0#1 _ t0 hcfg0.aarch64 hcfg0.aa64el0
  have hexp1 : AdvSIMDExpandImm 1#1 15#4 (a +++ b +++ c +++ dBit +++ e +++ f +++ g +++ h) t0 =
      .ok (expanded 1#1 15#4 (a +++ b +++ c +++ dBit +++ e +++ f +++ g +++ h)) t1 :=
    expand15_run 1#1 _ t0 hcfg0.aarch64 hcfg0.aa64el0
  rcases bit1_cases op with rfl | rfl <;> rcases bit1_cases q with rfl | rfl
  · simp only [fullProgram, fmovReserved, prog_run_bump, run_bumps, BitVec.reduceBEq,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [(hEod.eod_bind bti _ _ t1 hbti1 hcfg1.aarch64 hcfg1.aa64el0
      (writeImm_run false ⟨rd.toNat, rd.isLt⟩ _ t1 hcfg1)).symm]
    simp (config := { decide := true }) only [decode_fmov_advsimd_aarch64_instrs_vector_logical,
      repeatImm, dataSize, bind, EStateM.bind, pure, EStateM.pure, occLabel_run,
      undefined_ImmediateOp, PreSail.internal_pick_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get, hexp0, hexp1, Bool.true_and, Bool.and_false, Bool.false_and,
          Bool.and_true, Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
    first | rfl | (erw [hexp1]; rfl)
  · simp only [fullProgram, fmovReserved, prog_run_bump, run_bumps, BitVec.reduceBEq,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [(hEod.eod_bind bti _ _ t1 hbti1 hcfg1.aarch64 hcfg1.aa64el0
      (writeImm_run true ⟨rd.toNat, rd.isLt⟩ _ t1 hcfg1)).symm]
    simp (config := { decide := true }) only [decode_fmov_advsimd_aarch64_instrs_vector_logical,
      repeatImm, dataSize, bind, EStateM.bind, pure, EStateM.pure, occLabel_run,
      undefined_ImmediateOp, PreSail.internal_pick_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get, hexp0, hexp1, Bool.true_and, Bool.and_false, Bool.false_and,
          Bool.and_true, Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
    first | rfl | (erw [hexp1]; rfl)
  · simp only [fullProgram, fmovReserved, prog_run_bump, BitVec.reduceBEq, Bool.and_self,
      ↓reduceIte]
    rw [(hEod.eod_bind bti _ _ t0 hbti0 hcfg0.aarch64 hcfg0.aa64el0 rfl).symm]
    simp (config := { decide := true }) only [decode_fmov_advsimd_aarch64_instrs_vector_logical,
      bind, EStateM.bind, pure, EStateM.pure, occLabel_run, undefined_ImmediateOp,
      PreSail.internal_pick_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
      EStateM.get, Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
    cases __ArmCertEndOfDecode () t0 <;> rfl
  · simp only [fullProgram, fmovReserved, prog_run_bump, run_bumps, BitVec.reduceBEq,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [(hEod.eod_bind bti _ _ t1 hbti1 hcfg1.aarch64 hcfg1.aa64el0
      (writeImm_run true ⟨rd.toNat, rd.isLt⟩ _ t1 hcfg1)).symm]
    simp (config := { decide := true }) only [decode_fmov_advsimd_aarch64_instrs_vector_logical,
      repeatImm, dataSize, bind, EStateM.bind, pure, EStateM.pure, occLabel_run,
      undefined_ImmediateOp, PreSail.internal_pick_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get, hexp0, hexp1, Bool.true_and, Bool.and_false, Bool.false_and,
          Bool.and_true, Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
    first | rfl | (erw [hexp1]; rfl)

-- 2. VectorArithmetic USHL vector (1 form)
namespace UnsignedShift

def shifted (value shift : Int) : Int :=
  if shift ≥b 0 then _shl_int_general value shift
  else Int.shiftr value (Sail.Int.toNatChecked (-shift))

def shiftByte {w : Nat} (v : BitVec w) : Int :=
  (Sail.BitVec.extractLsb v 7 0).toInt

def laneValue {wide : Bool} (l : Layout wide)
    (operand1 operand2 : BitVec (dataSize wide)) (i : Nat) : BitVec l.bits :=
  let value := (element operand1 i l.bits).toNat
  let shift := shiftByte (element operand2 i l.bits)
  lowBits l.bits (shifted value shift)


private theorem shifted_run (value shift : Int) (s : State) :
    ((if shift ≥b 0 then EStateM.pure (_shl_int_general value shift) else RShr value (-shift)
        false) :
      SailM Int) s = .ok (shifted value shift) s := by
  by_cases nonnegative : 0 ≤ shift
  · have test : (shift ≥b 0) = true := decide_eq_true nonnegative
    simp only [test, ↓reduceIte, shifted, Pure.pure, EStateM.pure]
  · have test : (shift ≥b 0) = false := decide_eq_false nonnegative
    have positive : ((-shift) >b 0) = true := decide_eq_true (by omega)
    simp only [test, shifted, Bool.false_eq_true, ↓reduceIte, RShr, positive, ArmFull.assert,
      PreSail.assert, bind, EStateM.bind, pure, EStateM.pure]

private noncomputable def laneBody {datasize : Nat} (esize : Nat) (operand1 operand2 : BitVec
    datasize)
    (i : Int) (acc : BitVec datasize × Bool) : SailM (ForInStep (BitVec datasize × Bool)) := do
  let (result, sat) := acc
  let next ← do
    let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand1 i esize)) ) : SailM
      (BitVec esize) )
    let element ← (( do (asl_Int w__0 true) ) : SailM Int )
    let w__1 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand2 i esize)) ) : SailM
      (BitVec esize) )
    let shift : Int := (BitVec.toInt (Sail.BitVec.extractLsb w__1 7 0))
    let element ← (( do
      if ((shift ≥b 0) : Bool)
      then
        (let element : Int := (_shl_int_general element shift)
        (pure (element)))
      else
        (do
          let shift : Int := (Neg.neg shift)
          (RShr element shift false)) ) : SailM Int )
    let element : Int := element
    if (false : Bool)
    then
      (do
        let (__tup_0, __tup_1) ← (( do
          ((fun (x0, x1) => ((Sail.BitVec.castWidth x0), x1)) <$> (SatQ element esize
            true)) ) : SailM ((BitVec esize) × Bool) )
        let w__3 ← (( do (Elem_set result i esize (Sail.BitVec.castWidth __tup_0)) ) : SailM
          (BitVec datasize) )
        let result := (w__3 : (BitVec datasize))
        let sat : Bool := __tup_1
        if (sat : Bool)
        then
          (do
            let w__4 ← (( do readReg Register.FPSR ) : SailM (BitVec 64) )
            writeReg Register.FPSR (Sail.BitVec.updateSubrange w__4 27 27 1#1))
        else (pure (()))
        (pure ((result, sat))))
    else
      (do
        let w__5 ← (( do
          (Elem_set result i esize
            (Sail.BitVec.castWidth (integer_subrange element (esize -i 1) 0))) ) : SailM
          (BitVec datasize) )
        let result := (w__5 : (BitVec datasize))
        (pure ((result, sat))))
  pure (.yield next)

private def laneStep {wide : Bool} (l : Layout wide)
    (operand1 operand2 : BitVec (dataSize wide)) (i : Nat)
    (acc : BitVec (dataSize wide) × Bool) : BitVec (dataSize wide) × Bool :=
  (insert acc.1 i l.bits (laneValue l operand1 operand2 i), acc.2)

private theorem laneBody_run {wide : Bool} (l : Layout wide)
    (a b : BitVec (dataSize wide)) (i : Nat) (hi : i < l.lanes)
    (acc : BitVec (dataSize wide) × Bool) (s : State) :
    laneBody l.bits a b i acc s = .ok (.yield (laneStep l a b i acc)) s := by
  have readA := element_run a i l.bits (l.srcBound i hi) s
  have readB := element_run b i l.bits (l.srcBound i hi) s
  have write := insert_run acc.1 i l.bits (laneValue l a b i) (l.srcBound i hi) s
  rcases acc with ⟨seed, sat⟩
  simp only [laneBody, bind, EStateM.bind, Functor.map, EStateM.map, readA,
    Sail.BitVec.castWidth_eq, extendedLane_run l.width_pos, extendedLane, ↓reduceIte,
    readB, shifted_run, pure, EStateM.pure, Bool.false_eq_true]
  dsimp only [laneValue, shiftByte, lowBits, Prod.fst] at write
  rw [write]
  rfl

private noncomputable def lanes (datasize esize : Nat) (elements : Int)
    (operand1 operand2 : BitVec datasize) (result : BitVec datasize) (sat : Bool) :
    SailM (BitVec datasize × Bool) :=
  (( do
      let loop_e_lower : Nat := 0
      let loop_e_upper : Int := (elements -i 1)
      (do
        let mut loop_vars := (result, sat)
        for e in [loop_e_lower:loop_e_upper:1]i do
          let (result, sat) := loop_vars
          loop_vars ← do
            let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand1 e esize)) ) : SailM
              (BitVec esize) )
            let element ← (( do (asl_Int w__0 true) ) : SailM Int )
            let w__1 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand2 e esize)) ) : SailM
              (BitVec esize) )
            let shift : Int := (BitVec.toInt (Sail.BitVec.extractLsb w__1 7 0))
            let element ← (( do
              if ((shift ≥b 0) : Bool)
              then
                (let element : Int := (_shl_int_general element shift)
                (pure (element)))
              else
                (do
                  let shift : Int := (Neg.neg shift)
                  (RShr element shift false)) ) : SailM Int )
            let element : Int := element
            if (false : Bool)
            then
              (do
                let (__tup_0, __tup_1) ← (( do
                  ((fun (x0, x1) => ((Sail.BitVec.castWidth x0), x1)) <$> (SatQ element esize
                    true)) ) : SailM ((BitVec esize) × Bool) )
                let w__3 ← (( do (Elem_set result e esize (Sail.BitVec.castWidth __tup_0)) ) : SailM
                  (BitVec datasize) )
                let result := (w__3 : (BitVec datasize))
                let sat : Bool := __tup_1
                if (sat : Bool)
                then
                  (do
                    let w__4 ← (( do readReg Register.FPSR ) : SailM (BitVec 64) )
                    writeReg Register.FPSR (Sail.BitVec.updateSubrange w__4 27 27 1#1))
                else (pure (()))
                (pure ((result, sat))))
            else
              (do
                let w__5 ← (( do
                  (Elem_set result e esize
                    (Sail.BitVec.castWidth (integer_subrange element (esize -i 1) 0))) ) : SailM
                  (BitVec datasize) )
                let result := (w__5 : (BitVec datasize))
                (pure ((result, sat))))
        (pure loop_vars)) ) : SailM ((BitVec datasize) × Bool) )

def packedResult {wide : Bool} (l : Layout wide) (a b : BitVec (dataSize wide)) :
    BitVec (dataSize wide) :=
  (List.range' 0 l.lanes).foldl (fun r i => insert r i l.bits (laneValue l a b i)) 0

private theorem lanes_run {wide : Bool} (l : Layout wide) (a b : BitVec (dataSize wide))
    (seed : BitVec (dataSize wide)) (unknown : Bool) (s : State) :
    (do let (v, _) ← lanes (dataSize wide) l.bits l.lanes a b seed unknown
        pure v : SailM (BitVec (dataSize wide))) s = .ok (packedResult l a b) s := by
  change EStateM.bind (EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds l.lanes) (seed, unknown) (laneBody l.bits a b))
    (fun v => pure v)) (fun v => pure v.1) s = _
  simp only [EStateM.bind, v10RangeFoldRunN _ _ _ (laneBody_run l a b), pure, EStateM.pure]
  rw [fold_project _ Prod.fst _ (fun r i => insert r i l.bits (laneValue l a b i)) (by intros; rfl)]
  simp only [packedResult, insert_aligned _ _ _ (show 0 < l.bits from by
    have h := l.width_pos; omega)]
  exact congrArg (fun bits => EStateM.Result.ok bits s)
    (fold_seed (laneValue l a b) (by have h := l.width_pos; omega) l.covers seed 0)

def value {wide : Bool} (l : Layout wide) (n m : Fin 32) (r : Regs) : BitVec (dataSize wide) :=
  packedResult l (readV n (dataSize wide) r) (readV m (dataSize wide) r)


noncomputable def model {wide : Bool} (l : Layout wide) (d n m : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd d.val (dataSize wide) l.lanes
      l.bits m.val n.val false false true

private theorem write_lanes {wide : Bool} (l : Layout wide) (d : Fin 32) (a b : BitVec (dataSize
    wide))
    (seed : BitVec (dataSize wide)) (unknown : Bool) (s : State) :
    (do let (v, _) ← lanes (dataSize wide) l.bits l.lanes a b seed unknown
        V_set d.val (dataSize wide) v : SailM Unit) s =
      V_set d.val (dataSize wide) (packedResult l a b) s := by
  have h := lanes_run l a b seed unknown s
  cases outcome : lanes (dataSize wide) l.bits l.lanes a b seed unknown s with
  | error e t => simp [bind, EStateM.bind, outcome] at h
  | ok result t =>
    simp only [bind, EStateM.bind, outcome, pure, EStateM.pure] at h
    have value := (EStateM.Result.ok.inj h).1
    have state := (EStateM.Result.ok.inj h).2
    subst t
    exact value ▸ (by simp only [bind, EStateM.bind, outcome])

theorem model_run {wide : Bool} (l : Layout wide) (d n m : Fin 32) :
    VectorResult.ResultEquation (model l d n m) [4940, 4941] d (value l n m) := by
  intro s
  unfold model execute_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd
  have width : Sail.Int.toNatChecked (dataSize wide : Int) = dataSize wide := by simp
  cases h : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [CheckFPAdvSIMDEnabled64, bind, EStateM.bind, h]
  | ok checked t =>
    simp only [CheckFPAdvSIMDEnabled64, bind, EStateM.bind, h, width, Functor.map, EStateM.map,
      Sail.BitVec.castWidth_eq, readV_run n _ (VectorArithDotKernel.dataSize_legal wide) t,
          readV_run m _ (VectorArithDotKernel.dataSize_legal wide) t,
      occLabel_run, PreSail.undefined_bitvector_at, PreSail.undefined_bool_at, PreSail.chooseAt,
      get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
      BtiStep.bumpsState, List.foldl, value]
    exact write_lanes l d _ _ _ _ _

end UnsignedShift

def ushlVecProg (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) : Prog :=
  match Layout.fromEncoding size (q == 1#1) with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l => VectorResult.prog [4940, 4941] d (UnsignedShift.value l n m)

private noncomputable def ushlVecModelFor (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    SailM Unit :=
  match Layout.fromEncoding size (q == 1#1) with
  | none => sailThrow (.Error_Undefined ())
  | some l => UnsignedShift.model l d n m

theorem step_ushl_vec {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd
      = Form.value
      Form.ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (ushlVecProg size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run
              s := by
  refine eodStep (m := ushlVecModelFor size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat,
      rm.isLt⟩)
    ready hbti ?_ ?_
  · let segs := blocks (real := real) pc word
    have hseg : 13 < segs.length := by change 13 < 16; decide
    let arm := segs[13].get ⟨5, by change 5 < 37; decide⟩
    have hp : word &&& 0xBF20FC00#32 = 0x2E204400#32 := pinned
    have hroute := decodeCertified (real := real) pc s 13 hseg none 918 arm hp
      (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
      (by decide +kernel) rfl
    rw [hroute]
    have h11 : fld word 11 1 = 0#1 := sliceOfMask (lo := 11) (len := 1) hp (by decide)
    have h12 : fld word 12 1 = 0#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
    have hu : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
    change decode_ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd
      (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 12 1) (fld word 16 5)
      (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
    rw [hrd, hrn, h11, h12, hrm, hsz, hu, hq]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
      simp (config := { decide := true }) only [
        decode_ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd,
            ushlVecModelFor, UnsignedShift.model, Layout.fromEncoding,
        Layout.bits, Layout.lanes, dataSize, BitVec.reduceBEq, Bool.false_eq_true,
        Bool.true_eq, ↓reduceIte, nat, BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;>
            rfl
  · cases hl : Layout.fromEncoding size (q == 1#1) with
    | none => simp only [ushlVecModelFor, ushlVecProg, hl]; rfl
    | some l =>
      simp only [ushlVecModelFor, ushlVecProg, hl]
      exact hVR.result_run (VectorArithDotKernel.dataSize_legal (q == 1#1))
        (UnsignedShift.model_run l ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩) _
        (hRdy.preparedConfig ready _ [])

end IsaWitness.ModelIface.Decode.FormsStep.VectorLogicalFmovUshl
