/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.FpToIntValue
public import IsaWitness.ModelIface.Decode.FormsStep.FpSimdPrecisionValue

/-!
# `FormsStep` for `FJCVTZS` (1 form, D963)
-/

@[expose] public noncomputable section
open Sail Sail.SailReal Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open ArmFull.FPType ArmFull.FPExc
open IsaWitness.Std IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.FpKit
open IsaWitness.ModelIface.Decode.FormsStep.FpEffects
open IsaWitness.ModelIface.Decode.FormsStep.FpExecution
open IsaWitness.ModelIface.Decode.FormsStep.FpUnpack
open IsaWitness.ModelIface.Decode.FormsStep.SimdFpRoundIntN
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.ScalarFpJsCvt

def setNZCV (nzcv : BitVec 4) (r : Regs) : Regs :=
  { r with PSTATE :=
      { r.PSTATE with
        N := Sail.BitVec.extractLsb nzcv 3 3
        Z := Sail.BitVec.extractLsb nzcv 2 2
        C := Sail.BitVec.extractLsb nzcv 1 1
        V := Sail.BitVec.extractLsb nzcv 0 0 } }

abbrev Unpacked {real : Type} := FPType × BitVec 1 × real
abbrev Result := BitVec 32 × BitVec 1

section
variable {real : Type} [SailReal real]

abbrev truncate (value : real) : Int × real :=
  let floor := round_down value
  let error := sub_real value (to_real floor)
  (if bne error 0 && floor <b 0 then floor + 1 else floor, error)

def signedRemainder (x : Int) : Int :=
  let modulus : Int := 2 ^i 32
  let quotient := div_real (to_real x) (to_real modulus)
  if x <b 0 then x -i (modulus *i round_up quotient)
  else x -i (modulus *i round_down quotient)

def zeroFlag (op : BitVec 64) (sgn : BitVec 1) (value : real) (valid : BitVec 1) : BitVec 1 :=
  if (sgn == 1#1) && eq_real value 0 then 0#1
  else if ((sgn == 0#1) && eq_real value 0) && !(IsZero (Sail.BitVec.extractLsb op 51 0))
  then 0#1
  else valid

def boxed (ty : FPType) (i : Int) : BitVec 32 :=
  Sail.BitVec.castWidth
    (integer_subrange (if ty == .FPType_Infinity then 0 else signedRemainder (real := real) i) 31 0)

def flags (z : BitVec 1) : BitVec 4 := (0#1 +++ z) +++ 0#2
def executeSites : List Nat := [4196, 4197, 4198]
def decodeSites : List Nat := [4229, 4230, 4231]

noncomputable def execute (d : BitVec 5) (n : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_float_convert_int (real := real) d.toNat 64 32 n.val
    .FPConvOp_CVT_FtoI_JS 0 .FPRounding_ZERO false

noncomputable def complete (op : BitVec 64) (fpcr : BitVec 64)
    (unpacked : Unpacked (real := real)) : Effects Result :=
  let (ty, sgn, value) := unpacked
  let (i, err) := truncate value
  let word := boxed (real := real) ty i
  let finish (z : BitVec 1) : Effects Result :=
    .bump 1151 <|
      if (i <b (Neg.neg (2 ^i 31))) || (i >b ((2 ^i 31) -i 1)) then
        .fpException .FPExc_InvalidOp fpcr (.pure (word, 0#1))
      else if bne err 0 then
        .fpException .FPExc_Inexact fpcr (.pure (word, 0#1))
      else .pure (word, zeroFlag op sgn value z)
  if (ty == .FPType_SNaN) || (ty == .FPType_QNaN) then
    .fpException .FPExc_InvalidOp fpcr (finish 0#1)
  else finish 1#1

noncomputable def computation (op : BitVec 64) (fpcr : BitVec 64) : Effects Result :=
  .bump 1148 <| .bump 1149 <| .bump 1150 <| do
    let alternative ← Effects.alternateFP
    let fpexc := !(alternative && _get_FPCRType_AH fpcr == 1#1)
    let unpacked ← unpackWithExceptions (real := real) .double op fpcr fpexc
    complete op fpcr unpacked

private noncomputable def rawTail (op : BitVec 64) (fpcr : BitVec 64)
    (w__4 : Unpacked (real := real)) : SailM Result := do
  let N : Nat := 32
  let (fptype, sign, value_name) := w__4
  let z : (BitVec 1) := 1#1
  let z ← (( do
    if (((BEq.beq fptype FPType_SNaN) || (BEq.beq fptype FPType_QNaN)) : Bool)
    then (do (FPProcessException FPExc_InvalidOp fpcr); (pure (0#1)))
    else (pure (z)) ) : SailM (BitVec 1) )
  let int_result : Int := (round_down value_name)
  let error : real := (sub_real value_name (to_real int_result))
  let round_it_up : Bool := ((bne error (0)) && (int_result <b 0))
  let int_result : Int := if (round_it_up : Bool) then (int_result +i 1) else int_result
  let result ← (( do (undefined_int_at (← occLabel 1151) ()) ) : SailM Int )
  let result : Int :=
    if ((int_result <b 0) : Bool)
    then
      (int_result -i ((2 ^i 32) *i (round_up (div_real (to_real int_result) (to_real (2 ^i 32))))))
    else
      (int_result -i ((2 ^i 32) *i
        (round_down (div_real (to_real int_result) (to_real (2 ^i 32))))))
  let z ← (( do
    if (((int_result <b (Neg.neg (2 ^i 31))) || (int_result >b ((2 ^i 31) -i 1))) : Bool)
    then (do (FPProcessException FPExc_InvalidOp fpcr); (pure (0#1)))
    else
      (do
        if ((bne error (0)) : Bool)
        then (do (FPProcessException FPExc_Inexact fpcr); (pure (0#1)))
        else
          (let z : (BitVec 1) :=
            if (((sign == 1#1) && (eq_real value_name (0))) : Bool) then 0#1
            else
              (if ((((sign == 0#1) && (eq_real value_name (0))) && (! (IsZero
                       (Sail.BitVec.extractLsb op 51 0)))) : Bool)
              then 0#1 else z)
          (pure (z)))) ) : SailM (BitVec 1) )
  let result : Int := if ((BEq.beq fptype FPType_Infinity) : Bool) then 0 else result
  (pure (((Sail.BitVec.castWidth (integer_subrange result (N -i 1) 0)), z)))

private theorem deadInt {α : Type} (label : ChoiceLabel) (tail : SailM α) :
    (undefined_int_at label () >>= fun _ => tail) = tail := by
  funext s; rfl

private theorem bindIf {α β : Type} (condition : Prop) [Decidable condition]
    (yes no : SailM α) (next : α → SailM β) :
    ((if condition then yes else no) >>= next) =
      if condition then yes >>= next else no >>= next := by
  split <;> rfl

private theorem pureStep {α β : Type} (a : α) (next : α → SailM β) :
    EStateM.bind (EStateM.pure a) next = next a := by
  funext s; rfl

private theorem complete_sail (op : BitVec 64) (fpcr : BitVec 64)
    (unpacked : Unpacked (real := real)) :
    (complete op fpcr unpacked).sail = rawTail op fpcr unpacked := by
  obtain ⟨ty, sgn, value⟩ := unpacked
  unfold complete rawTail
  simp only [Effects.sail_if, Effects.sail_pure, Effects.sail, map_eq_pure_bind, bind_assoc,
    pure_bind, Sail.BitVec.castWidth_eq, bind_pure, deadInt, truncate, zeroFlag, boxed,
    signedRemainder, bindIf, pure, Pure.pure]
  have width : ((32 : Nat) : Int) - 1 = 31 := rfl
  try simp only [Effects.sail_if, Effects.sail, pureStep, width]
  rfl

private noncomputable def rawModel (op : BitVec 64) (fpcr : BitVec 64) : SailM Result := do
  let N : Nat := 32
  let fptype ← (( do (undefined_FPType (← occLabel 1148) ()) ) : SailM FPType )
  let sign ← (( do (undefined_bitvector_at (← occLabel 1149) 1) ) : SailM (BitVec 1) )
  let value_name ← (( do (undefined_real_at (← occLabel 1150) ()) ) : SailM real )
  ArmFull.assert (((Sail.BitVec.length op) == 64) && (N == 32))
    "sail-inputs/03-v8_base.sail:17910.29-17910.30"
  let w__3 ← (( do
    (pure ((← do
          if ((← do (HaveAltFP ())) : Bool)
          then (do let w__1 ← (( do (UsingAArch32 ()) ) : SailM Bool )
                   (pure (((! w__1) : Bool))))
          else (pure false)) && (((_get_FPCRType_AH fpcr) == 1#1) : Bool))) ) : SailM Bool )
  let fpexc_idenorm : Bool := (! w__3)
  let w__4 ← (( do (FPUnpack__1 op fpcr fpexc_idenorm) ) : SailM (FPType × (BitVec 1) × real) )
  rawTail op fpcr w__4

theorem computation_sail
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    (op : BitVec 64) (fpcr : BitVec 64) :
    (computation (real := real) op fpcr).sail = FPToFixedJS (real := real) op fpcr true 32 := by
  change (computation (real := real) op fpcr).sail = rawModel op fpcr
  unfold computation rawModel
  simp only [Effects.sail, Effects.sail_bind_effect, Effects.sail_alternateFP,
    unpackWithExceptions_sail, complete_sail, Format.bits, Sail.BitVec.length, ArmFull.assert,
    PreSail.assert, Bool.true_eq, ↓reduceIte, Effects.alternateModel, map_eq_pure_bind, bind_assoc,
    pure_bind, Sail.BitVec.castWidth_eq, bind_pure]
  funext s
  simp (config := { decide := true }) only [bind, Bind.bind, EStateM.bind, occLabel_run,
    undefined_FPType, PreSail.internal_pick_at, PreSail.undefined_bitvector_at, undefined_real_at,
    PreSail.undefined_int_at, PreSail.undefined_nat_at, PreSail.chooseAt, get, getThe,
    MonadStateOf.get, EStateM.get, pure, EStateM.pure, ite_true]
  generalize hf : HaveAltFP () (bumpState 1150 (bumpState 1149 (bumpState 1148 s))) = enabled
  cases enabled with
  | error e out => rfl
  | ok yes out =>
    cases yes
    · rfl
    · simp only [Bool.true_eq, ↓reduceIte, EStateM.bind, EStateM.pure]
      cases UsingAArch32 () out <;> rfl

def finish (dst : BitVec 5) (result : Result) : Prog :=
  .setRegs (fun _ => setNZCV (flags result.2)) [.nzcv]
    (GprResult.prog [] dst (fun _ => Sail.BitVec.zeroExtend result.1 64))

private def writeFlags (nzcv : BitVec 4) : SailM Unit := do
  let r ← readReg Register.PSTATE
  writeReg Register.PSTATE { r with N := Sail.BitVec.extractLsb nzcv 3 3 }
  let r ← readReg Register.PSTATE
  writeReg Register.PSTATE { r with Z := Sail.BitVec.extractLsb nzcv 2 2 }
  let r ← readReg Register.PSTATE
  writeReg Register.PSTATE { r with C := Sail.BitVec.extractLsb nzcv 1 1 }
  let r ← readReg Register.PSTATE
  writeReg Register.PSTATE { r with V := Sail.BitVec.extractLsb nzcv 0 0 }

private def finishModel (dst : BitVec 5) (result : Result) : SailM Unit := do
  writeFlags (flags result.2)
  X_set dst.toNat 32 result.1

private theorem finish_run
    [hGpr : IsaWitness.ModelIface.ModelFacts.Kit.GprResult.Facts]
    [hGprRegs : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
    (dst : BitVec 5) (result : Result) (s : State) :
    (finish dst result).run s = finishModel dst result s := by
  unfold finish finishModel writeFlags
  simp only [Prog.run, hGpr.run, Bind.bind, EStateM.bind, PreSail.readReg_apply,
    PreSail.writeReg_apply, Register.PSTATE_get, Register.PSTATE_set, setNZCV]
  rw [hGprRegs.x_write32_total_spec _ _ _ dst.isLt]
  by_cases hd : dst.toNat = 31 <;>
    simp only [Forms.AddSubShift.writeX64, hd, ↓reduceIte, BtiStep.bumpsState,
      List.foldl_nil] <;> rfl

noncomputable def transfer (d : BitVec 5) (n : Fin 32) (fpcr : BitVec 64) : Prog :=
  BtiStep.bumps executeSites (.peek (SimdReg.readV n 64) fun operand =>
    (computation (real := real) operand fpcr).lower (finish d))

private noncomputable def transferModel (d : BitVec 5) (n : Fin 32) (fpcr : BitVec 64) :
    SailM Unit := do
  let _ ← occLabel 4196
  let _ ← occLabel 4197
  let _ ← occLabel 4198
  let operand ← V_read n.val 64
  let result ← FPToFixedJS (real := real) operand fpcr true 32
  finishModel d result

private theorem transfer_run
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
    [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
    [hGpr : IsaWitness.ModelIface.ModelFacts.Kit.GprResult.Facts]
    [hGprRegs : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
    (d : BitVec 5) (n : Fin 32) (fpcr : BitVec 64)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (transfer (real := real) d n fpcr).run s = transferModel (real := real) d n fpcr s := by
  let t := BtiStep.bumpsState executeSites s
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [bumpsState_regs]
  have expansion : bumpState 4198 (bumpState 4197 (bumpState 4196 s)) = t := rfl
  have reading := readV_run n 64 Format.double.legal t
  unfold transfer transferModel
  rw [bumps_run]
  simp only [Prog.run, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
    occLabel_run, expansion, reading]
  rw [Effects.lower_run _ _ _ cfgT, computation_sail]
  cases done : FPToFixedJS (real := real) (SimdReg.readV n 64 t.regs) fpcr true 32 t <;>
    dsimp only [t] at done ⊢ <;>
    simp only [Bind.bind, EStateM.bind, done, finish_run]

noncomputable def program (d : BitVec 5) (n : Fin 32) : Prog :=
  checkAdvSimd (.peek fpcrAt fun fpcr =>
    askMerging (fun _ => fpcr) (fun _ => transfer (real := real) d n fpcr))

theorem execute_run
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
    [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
    [hVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
    [hRT : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.RangeTransfer.Facts]
    [hGpr : IsaWitness.ModelIface.ModelFacts.Kit.GprResult.Facts]
    [hGprRegs : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
    (d : BitVec 5) (n : Fin 32) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    execute (real := real) d n s = (program (real := real) d n).run s := by
  rw [program, ← hSA.checkAdvSimd_run _ s cfg.el0 cfg.noAArch32Above cfg.aa64el0]
  unfold execute execute_aarch64_instrs_float_convert_int CheckFPAdvSIMDEnabled64
  simp only [show (FPConvOp.FPConvOp_CVT_FtoI_JS == .FPConvOp_CVT_FtoI_JS) = true from rfl,
    show (FPConvOp.FPConvOp_CVT_FtoI_JS == .FPConvOp_CVT_ItoF) = false from rfl,
    Bool.true_eq, Bool.false_eq_true, Bool.false_and, ↓reduceIte, map_eq_pure_bind, bind_assoc,
    pure_bind, Sail.BitVec.castWidth_eq, bind_pure]
  cases h : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [Bind.bind, EStateM.bind, h]
  | ok v t =>
    cases v
    have same := checkAdvSimd_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 h
    have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [same]
    simp only [Bind.bind, EStateM.bind, h, fpcr_read_run, merging_run _ t cfgT,
      Prog.run, get, getThe, MonadStateOf.get, EStateM.get, askMerging_run]
    let mid := BtiStep.bumpsState (mergePlan (fpcrAt t.regs) t.regs).2 t
    have cfgM : ReadyBtiStep.ExecutionConfig mid.regs := by rwa [bumpsState_regs]
    rw [transfer_run _ _ _ mid cfgM]
    unfold transferModel
    simp (config := { decide := true }) only [Bind.bind, EStateM.bind, occLabel_run,
      PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure, ArmFull.assert, PreSail.assert, ite_true]
    rfl

end

def body (real : Type) [SailReal real] (bti : Bool) (rn rd : BitVec 5) : Prog :=
  BtiStep.bumps decodeSites (testRegs (fun r => featureAt r .FEAT_JSCVT)
    (EodCases.eodW bti (program (real := real) rd ⟨rn.toNat, rn.isLt⟩))
    (eodInvalid bti))

private theorem rejectBeforeExecute {α : Type} (tail : α → SailM Unit) (s : State) :
    EStateM.bind (EStateM.bind (__ArmCertEndOfDecode ())
      (fun _ => sailThrow (.Error_Undefined ()))) tail s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ())) s := by
  simp only [EStateM.bind]
  cases h : __ArmCertEndOfDecode () s <;>
    simp only [h, ArmFull.sailThrow, PreSail.sailThrow, EStateM.throw] <;> rfl

theorem step_fjcvtzs
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
    [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
    [hVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
    [hRT : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.RangeTransfer.Facts]
    [hGpr : IsaWitness.ModelIface.ModelFacts.Kit.GprResult.Facts]
    [hGprRegs : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.fjcvtzs_aarch64_instrs_float_convert_int s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.fjcvtzs_aarch64_instrs_float_convert_int.mask =
      Form.fjcvtzs_aarch64_instrs_float_convert_int.value)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.fjcvtzs_aarch64_instrs_float_convert_int.seeIndex r) [.bInt .SEE]
        (body real bti rn rd)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 3 < segs.length := by change 3 < 16; decide
  let arm := segs[3].get ⟨40, by change 40 < 43; decide⟩
  have hp : word &&& 0xfffffc00#32 = 0x1e7e0000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 3 hseg none 294 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixedOp : fld word 16 3 = 6#3 := sliceOfMask (lo := 16) (len := 3) hp (by decide)
  have fixedRm : fld word 19 2 = 3#2 := sliceOfMask (lo := 19) (len := 2) hp (by decide)
  have fixedFt : fld word 22 2 = 1#2 := sliceOfMask (lo := 22) (len := 2) hp (by decide)
  have fixedSf : fld word 31 1 = 0#1 := sliceOfMask (lo := 31) (len := 1) hp (by decide)
  rw [hroute]
  change decode_fjcvtzs_aarch64_instrs_float_convert_int (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 16 3) (fld word 19 2)
    (fld word 22 2) (fld word 31 1) _ = _
  rw [hrd, hrn, fixedOp, fixedRm, fixedFt, fixedSf]
  let t0 : State := { s with regs := Register.SEE.set 294 s.regs }
  change decode_fjcvtzs_aarch64_instrs_float_convert_int (real := real)
    rd rn 6#3 3#2 1#2 0#1 t0 = (body real bti rn rd).run t0
  rw [body, bumps_run]
  let t := BtiStep.bumpsState decodeSites t0
  have regs : t.regs = t0.regs := bumpsState_regs _ _
  have cfg0 : ReadyBtiStep.ExecutionConfig t0.regs := hRdy.preparedConfig ready 294 []
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [regs]
  have hbT : featureAt t.regs .FEAT_BTI = bti := by rwa [regs]
  change _ = (testRegs (fun r => featureAt r .FEAT_JSCVT)
    (EodCases.eodW bti (program (real := real) rd ⟨rn.toNat, rn.isLt⟩))
    (eodInvalid bti)).run t
  have selector : Sail.BitVec.extractLsb 6#3 2 1 +++ 3#2 = 15#4 := by decide
  have nonstandard :
      (Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb 15#4 3 2) == 0#2) = false := by
    decide
  have signed : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access 6#3 0]) == 1#1) = false := by
    decide
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have accRun : (EodCases.eodW bti
      (program (real := real) rd ⟨rn.toNat, rn.isLt⟩)).run t =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => execute (real := real) rd ⟨rn.toNat, rn.isLt⟩) t :=
    (hEod.eod_bind bti _ _ t hbT cfgT.aarch64 cfgT.aa64el0
      (execute_run rd ⟨rn.toNat, rn.isLt⟩ t cfgT)).symm
  cases hp : featureAt t.regs .FEAT_JSCVT <;>
    simp only [testRegs_run, hp, Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  all_goals
    have hpS : featureAt t0.regs .FEAT_JSCVT = _ := regs ▸ hp
    first | rw [accRun] | rw [eodInvalid_run _ _ hbT cfgT]
    unfold decode_fjcvtzs_aarch64_instrs_float_convert_int
    simp only [selector, nonstandard, signed, Bool.false_eq_true, ↓reduceIte, bind_assoc,
      pure_bind, HaveFJCVTZSExt, execute, nat]
    simp only [bind, EStateM.bind, PreSail.occLabel, undefined_FPConvOp, undefined_FPRounding,
      PreSail.internal_pick_at, PreSail.undefined_bool_at, PreSail.chooseAt, modifyGet,
      MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure, get, getThe,
      MonadStateOf.get, EStateM.get, feature_run, hpS, hp, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, Bool.true_eq, show (0#1 == 1#1) = false from rfl, ↓reduceIte]
  all_goals
    first
    | rfl
    | exact rejectBeforeExecute (fun (result : Bool × FPConvOp × FPRounding) =>
        EStateM.bind (__ArmCertEndOfDecode ()) (fun _ =>
          execute_aarch64_instrs_float_convert_int (real := real) rd.toNat 64 32 rn.toNat
            result.2.1 0 result.2.2 result.1)) t

end IsaWitness.ModelIface.Decode.FormsStep.ScalarFpJsCvt
