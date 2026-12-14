/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.FpSpecial

/-!
# `FormsStep` for `ScalarFP` compare forms: `FCMP`, `FCMPE`, `FCCMP`, `FCCMPE` (D963)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.FpKit
open IsaWitness.ModelIface.Decode.FormsStep.FpException
open IsaWitness.ModelIface.Decode.FormsStep.FpEffects
open IsaWitness.ModelIface.Decode.FormsStep.FpExecution
open IsaWitness.ModelIface.Decode.FormsStep.FpUnpack
open IsaWitness.ModelIface.Decode.FormsStep.FpSpecial
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.ModelIface.Decode.FormsStep.ScalarFpCompare

def setNZCV (flags : BitVec 4) (r : Regs) : Regs :=
  { r with PSTATE :=
    { r.PSTATE with
      N := Sail.BitVec.extractLsb flags 3 3
      Z := Sail.BitVec.extractLsb flags 2 2
      C := Sail.BitVec.extractLsb flags 1 1
      V := Sail.BitVec.extractLsb flags 0 0 } }

def eventBits (taken : Bool) (old : BitVec 64) : BitVec 64 :=
  BitVec.update old 6 (Bit (if !taken then 1#1 else 0#1))

def subclassBits (old : BitVec 8) : BitVec 8 := BitVec.update old 0 (Bit 1#1)

def recordSample (taken : Bool) (r : Regs) : Regs :=
  Register.SPESampleOpType.set .OpType_Other <|
    Register.SPESampleClass.set 0#2 <|
    Register.SPESampleSubclass.set (subclassBits (Register.SPESampleSubclass.get r)) <|
    Register.SPESampleEvents.set (eventBits taken (Register.SPESampleEvents.get r)) r

def sampleFootprint : Footprint :=
  [.bBitVec_64 .SPESampleEvents, .bBitVec_8 .SPESampleSubclass,
   .bBitVec_2 .SPESampleClass, .field .SPESampleOpType]

def sampleProg (taken : Bool) : Prog :=
  .test (fun s => Register.SPESampleInFlight.get s.regs)
    (.setRegs (fun _ => recordSample taken) sampleFootprint .done) .done

private theorem record_run (taken : Bool) (s : State) :
    SPESampleAddOpOther true taken s = .ok () { s with regs := recordSample taken s.regs } := by
  simp only [SPESampleAddOpOther, SPESampleAddOpOther__1, recordSample, eventBits, subclassBits,
    Bool.true_and, bind, EStateM.bind, PreSail.readReg_apply, PreSail.writeReg_apply]
  rfl

def signaling (ty : FPType) : Bool := ty == .FPType_SNaN
def nan (ty : FPType) : Bool := signaling ty || ty == .FPType_QNaN

def result {real : Type} [SailReal real] (fmt : Format) (a b : FPType × BitVec 1 × real)
    (signalAll : Bool) (fpcr : BitVec 64) : Effects (BitVec 4) := do
  if nan a.1 || nan b.1 then
    if signaling a.1 || signaling b.1 || signalAll then
      Effects.signal .FPExc_InvalidOp fpcr
    pure 0b0011#4
  else
    let flags := if eq_real a.2.2 b.2.2 then 0b0110#4
      else if lt_real a.2.2 b.2.2 then 0b1000#4 else 0b0010#4
    processDenorms fmt a.1 b.1 fpcr
    pure flags

private def resultModel {real : Type} [SailReal real] (fmt : Format)
    (a b : FPType × BitVec 1 × real) (signalAll : Bool) (fpcr : BitVec 64) : SailM (BitVec 4) := do
  if nan a.1 || nan b.1 then
    if signaling a.1 || signaling b.1 || signalAll then
      FPProcessException .FPExc_InvalidOp fpcr
    pure 0b0011#4
  else
    let flags := if eq_real a.2.2 b.2.2 then 0b0110#4
      else if lt_real a.2.2 b.2.2 then 0b1000#4 else 0b0010#4
    FPProcessDenorms a.1 b.1 fmt.bits fpcr
    pure flags

private theorem result_sail
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    {real : Type} [SailReal real] (fmt : Format) (a b : FPType × BitVec 1 × real)
    (signalAll : Bool) (fpcr : BitVec 64) :
    (result fmt a b signalAll fpcr).sail = resultModel fmt a b signalAll fpcr := by
  unfold result resultModel
  simp only [Effects.sail_bind_effect, Effects.sail_if, Effects.sail_pure,
    Effects.sail_signal, processDenorms_sail]
  rfl

private theorem bump_sail {A : Type} (site : Nat) (body : Effects A) :
    (Effects.bump site body).sail = (do let _ ← occLabel site; body.sail : SailM A) := rfl

def value {real : Type} [SailReal real] (fmt : Format) (a b : BitVec fmt.bits)
    (signalAll : Bool) (fpcr : BitVec 64) : Effects (BitVec 4) :=
  .bump 935 <| .bump 936 <| .bump 937 <| .bump 938 <| .bump 939 <| .bump 940 <| do
    let x ← unpack (real := real) fmt a fpcr
    let y ← unpack (real := real) fmt b fpcr
    .bump 941 (result fmt x y signalAll fpcr)

theorem value_sail
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    {real : Type} [SailReal real] (fmt : Format) (a b : BitVec fmt.bits)
    (signalAll : Bool) (fpcr : BitVec 64) :
    (value (real := real) fmt a b signalAll fpcr).sail =
      FPCompare (real := real) a b signalAll fpcr := by
  have width : ((Sail.BitVec.length b == 16) ||
    ((Sail.BitVec.length b == 32) || (Sail.BitVec.length b == 64))) = true := by
    cases fmt <;> rfl
  unfold value FPCompare
  simp only [bump_sail, Effects.sail_bind_effect, unpack_sail, result_sail, resultModel,
    nan, signaling]
  funext s
  simp only [Bind.bind, EStateM.bind, occLabel_run, bumpState, undefined_FPType,
    PreSail.internal_pick_at, PreSail.undefined_bitvector_at, undefined_real_at,
    PreSail.undefined_int_at, PreSail.undefined_nat_at,
    PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
    ArmFull.assert, PreSail.assert, width, Bool.true_eq, ↓reduceIte]
  rfl

inductive Selection where
  | uncond (compareZero : Bool)
  | cond (condition fallback : BitVec 4)

def operand (fmt : Format) (m : Fin 32) (compareZero : Bool) (r : Regs) : BitVec fmt.bits :=
  if compareZero then zero fmt 0#1 else SimdReg.readV m fmt.bits r

def finishCmp (sample : Option Bool) (flags : BitVec 4) : Prog :=
  .setRegs (fun _ => setNZCV flags) [.nzcv] (sample.elim .done sampleProg)

private def writeFlags (flags : BitVec 4) : SailM Unit := do
  let r ← readReg Register.PSTATE
  writeReg Register.PSTATE { r with N := Sail.BitVec.extractLsb flags 3 3 }
  let r ← readReg Register.PSTATE
  writeReg Register.PSTATE { r with Z := Sail.BitVec.extractLsb flags 2 2 }
  let r ← readReg Register.PSTATE
  writeReg Register.PSTATE { r with C := Sail.BitVec.extractLsb flags 1 1 }
  let r ← readReg Register.PSTATE
  writeReg Register.PSTATE { r with V := Sail.BitVec.extractLsb flags 0 0 }

private theorem writeFlags_run (flags : BitVec 4) (s : State) :
    writeFlags flags s = .ok () { s with regs := setNZCV flags s.regs } := by
  simp only [writeFlags, Bind.bind, EStateM.bind, PreSail.readReg_apply, PreSail.writeReg_apply,
    Register.PSTATE_get, Register.PSTATE_set, setNZCV]

private def record (taken : Bool) : SailM Unit := do
  let flight : Bool ← readReg Register.SPESampleInFlight
  if flight then SPESampleAddOpOther true taken else pure ()

private def finishModel (sample : Option Bool) (flags : BitVec 4) : SailM Unit :=
  match sample with
  | none => writeFlags flags
  | some taken => writeFlags flags >>= fun _ => record taken

private theorem finishCmp_run (sample : Option Bool) (flags : BitVec 4) (s : State) :
    (finishCmp sample flags).run s = finishModel sample flags s := by
  cases sample
  · simp only [finishCmp, finishModel, Prog.run, Option.elim, writeFlags_run,
      bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, set, MonadStateOf.set,
      EStateM.set, pure, EStateM.pure]
  · rename_i taken
    simp only [finishCmp, finishModel, Prog.run, Option.elim, record, Bind.bind, EStateM.bind,
      writeFlags_run, sampleProg, PreSail.readReg_apply, get, getThe, MonadStateOf.get,
      EStateM.get, set, MonadStateOf.set, EStateM.set, pure, EStateM.pure]
    split
    · simp only [record_run]; rfl
    · rfl

def calculate {real : Type} [SailReal real] (fmt : Format) (n m : Fin 32)
    (compareZero signalAll : Bool) (sample : Option Bool) : Prog :=
  .peek (SimdReg.readV n fmt.bits) fun a =>
  .peek (operand fmt m compareZero) fun b =>
  .peek fpcrAt fun fpcr => (value (real := real) fmt a b signalAll fpcr).lower (finishCmp sample)

def program {real : Type} [SailReal real] (kind : Selection) (fmt : Format)
    (n m : Fin 32) (signalAll : Bool) : Prog :=
  checkFpen <| match kind with
  | .uncond compareZero => calculate (real := real) fmt n m compareZero signalAll none
  | .cond cond fallback =>
    .bump 669 (.test (fun s => condHolds cond s.regs.PSTATE)
      (calculate (real := real) fmt n m false signalAll (some true))
      (finishCmp (some false) fallback))

private def calculateModel {real : Type} [SailReal real] (fmt : Format) (n m : Fin 32)
    (compareZero signalAll : Bool) (sample : Option Bool) : SailM Unit := do
  let a ← V_read n.val fmt.bits
  let b ← if compareZero then FPZero 0#1 fmt.bits else V_read m.val fmt.bits
  let fpcr ← FPCR_read ()
  let flags ← FPCompare (real := real) a b signalAll fpcr
  finishModel sample flags

private theorem calculate_run
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hEod : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
    [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
    {real : Type} [SailReal real] (fmt : Format) (n m : Fin 32)
    (compareZero signalAll : Bool) (sample : Option Bool) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (calculate (real := real) fmt n m compareZero signalAll sample).run s =
      calculateModel (real := real) fmt n m compareZero signalAll sample s := by
  simp only [calculate, Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
    Effects.lower_run _ _ s cfg, value_sail]
  unfold calculateModel
  cases compareZero <;>
    simp only [Bind.bind, EStateM.bind, operand, Bool.false_eq_true, ↓reduceIte, fpcr_read_run,
      readV_run n fmt.bits fmt.legal s, readV_run m fmt.bits fmt.legal s,
      zero_run fmt 0#1 s, EStateM.pure, Pure.pure, finishCmp_run]

def execute {real : Type} [SailReal real] (kind : Selection) (fmt : Format)
    (n m : Fin 32) (signalAll : Bool) : SailM Unit :=
  match kind with
  | .uncond compareZero =>
    execute_aarch64_instrs_float_compare_uncond (real := real) compareZero fmt.bits m.val n.val
      signalAll
  | .cond cond fallback =>
    execute_aarch64_instrs_float_compare_cond (real := real) cond fmt.bits fallback m.val n.val
      signalAll

theorem execute_run
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hEod : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
    [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
    {real : Type} [SailReal real] (kind : Selection) (fmt : Format) (n m : Fin 32)
    (signalAll : Bool) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    execute (real := real) kind fmt n m signalAll s =
      (program (real := real) kind fmt n m signalAll).run s := by
  unfold program
  rw [← hSA.checkFpen_run _ s cfg.el0 cfg.noAArch32Above cfg.aa64el0]
  cases kind with
  | uncond compareZero =>
    unfold execute execute_aarch64_instrs_float_compare_uncond CheckFPEnabled64
    simp only [map_eq_pure_bind, bind_assoc, pure_bind, bind_pure, Sail.BitVec.castWidth_eq]
    cases h : AArch64_CheckFPEnabled () s with
    | error e t => simp only [Bind.bind, EStateM.bind, h]
    | ok checked t =>
      cases checked
      have same := hSA.checkFPEnabled_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 h
      have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [same]
      simp only [Bind.bind, EStateM.bind, h]
      rw [calculate_run fmt n m compareZero signalAll none t cfgT]
      cases compareZero <;>
        simp only [calculateModel, Bind.bind, EStateM.bind, finishModel, writeFlags,
          Bool.false_eq_true, ↓reduceIte]
  | cond cond fallback =>
    unfold execute execute_aarch64_instrs_float_compare_cond CheckFPEnabled64
    simp only [map_eq_pure_bind, bind_assoc, pure_bind, bind_pure, Sail.BitVec.castWidth_eq]
    cases h : AArch64_CheckFPEnabled () s with
    | error e t => simp only [Bind.bind, EStateM.bind, h]
    | ok checked t =>
      cases checked
      have same := hSA.checkFPEnabled_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 h
      have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [same]
      let mid := bumpState 669 t
      have c : ConditionHolds cond t = .ok (condHolds cond t.regs.PSTATE) mid :=
        condition_run cond t
      have midSame : mid.regs = t.regs := rfl
      have condStable : condHolds cond (bumpState 669 t).regs.PSTATE =
          condHolds cond t.regs.PSTATE := rfl
      cases take : condHolds cond t.regs.PSTATE
      · simp only [Bind.bind, EStateM.bind, h, Prog.run, occLabel_run, c,
          readV_run n fmt.bits fmt.legal t, readV_run m fmt.bits fmt.legal t,
          get, getThe, MonadStateOf.get, EStateM.get, condStable, take, Bool.false_eq_true,
          ↓reduceIte, Pure.pure, EStateM.pure, finishCmp_run, finishModel, writeFlags, record,
          PreSail.readReg_apply, PreSail.writeReg_apply, Register.PSTATE_get, Register.PSTATE_set]
        rfl
      · simp only [Bind.bind, EStateM.bind, h, Prog.run, occLabel_run, c,
          readV_run n fmt.bits fmt.legal t, readV_run m fmt.bits fmt.legal t,
          get, getThe, MonadStateOf.get, EStateM.get, condStable, take, Bool.true_eq,
          ↓reduceIte, Pure.pure, EStateM.pure]
        rw [calculate_run fmt n m false signalAll (some true) mid cfgT]
        simp only [calculateModel, Bind.bind, EStateM.bind, fpcr_read_run,
          readV_run n fmt.bits fmt.legal mid, readV_run m fmt.bits fmt.legal mid,
          Bool.false_eq_true, ↓reduceIte, finishModel, writeFlags, record, midSame]
        cases res : FPCompare (real := real) (SimdReg.readV n fmt.bits t.regs)
            (SimdReg.readV m fmt.bits t.regs) signalAll (fpcrAt t.regs) mid <;>
          simp only [res, PreSail.readReg_apply, PreSail.writeReg_apply,
            Register.PSTATE_get, Register.PSTATE_set] <;> rfl

def cmpBody (real : Type) [SailReal real] (kind : Selection) (signalAll bti : Bool)
    (ftype : BitVec 2) (rn rm : BitVec 5) : Prog :=
  let valid (fmt : Format) : Prog :=
    EodCases.eodW bti (program (real := real) kind fmt ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩
      signalAll)
  match Format.select ftype with
  | none => eodInvalid bti
  | some .half => testRegs (fun r => featureAt r .FEAT_FP16) (valid .half) (eodInvalid bti)
  | some .single => valid .single
  | some .double => valid .double

theorem step_fcmp
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
    [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (ftype : BitVec 2) (rm rn : BitVec 5) (zeroBit : BitVec 1) (s : State)
    (ready : UserReady Form.fcmp_float_aarch64_instrs_float_compare_uncond s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.fcmp_float_aarch64_instrs_float_compare_uncond.mask =
      Form.fcmp_float_aarch64_instrs_float_compare_uncond.value)
    (hft : fld word 22 2 = ftype) (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn) (hz : fld word 3 1 = zeroBit) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.fcmp_float_aarch64_instrs_float_compare_uncond.seeIndex r) [.bInt .SEE]
        (cmpBody real (.uncond (zeroBit == 1#1)) false bti ftype rn rm)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 3 < segs.length := by change 3 < 16; decide
  let arm := segs[3].get ⟨18, by change 18 < 43; decide⟩
  have hp : word &&& 0xFF20FC17#32 = 0x1E202000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 3 hseg none 272 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed4 : fld word 4 1 = 0#1 := sliceOfMask (lo := 4) (len := 1) hp (by decide)
  have opc : fld word 3 2 = 0#1 +++ zeroBit := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h4 := congrArg (fun w : BitVec 1 => w.getLsbD 0) fixed4
    have h3 := congrArg (fun w : BitVec 1 => w.getLsbD 0) hz
    simp only [fld, Sail.BitVec.slice, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] at h4 h3 ⊢
    rcases i with _ | i
    · simpa using h3
    · rcases i with _ | i
      · simpa using h4
      · omega
  rw [hroute]
  change decode_fcmp_float_aarch64_instrs_float_compare_uncond (real := real)
    (fld word 3 2) (fld word 5 5) (fld word 16 5) (fld word 22 2) _ = _
  rw [opc, hrn, hrm, hft]
  let t : State := { s with regs := Register.SEE.set 272 s.regs }
  change decode_fcmp_float_aarch64_instrs_float_compare_uncond (real := real)
    (0#1 +++ zeroBit) rn rm ftype t =
    (cmpBody real (.uncond (zeroBit == 1#1)) false bti ftype rn rm).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 272 []
  have validRun (fmt : Format) :
      (EodCases.eodW bti (program (real := real) (.uncond (zeroBit == 1#1)) fmt
        ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ false)).run t =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => execute (real := real) (.uncond (zeroBit == 1#1)) fmt
          ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ false) t :=
    (hEod.eod_bind bti _ _ t hb cfg.aarch64 cfg.aa64el0
      (execute_run (.uncond (zeroBit == 1#1)) fmt ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩
        false t cfg)).symm
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have zb : zeroBit = 0#1 ∨ zeroBit = 1#1 := by
    have hlt := zeroBit.isLt
    rcases (by omega : zeroBit.toNat = 0 ∨ zeroBit.toNat = 1) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  rcases zb with rfl | rfl <;> rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [cmpBody, Format.select, testRegs_run,
        hp16, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [validRun] | rw [invRun]
  all_goals
    unfold decode_fcmp_float_aarch64_instrs_float_compare_uncond
    simp (config := { decide := true }) only [execute, Format.bits, nat, HaveFP16Ext, feature_run,
      hp16, Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure]
    first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_fcmpe
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
    [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (ftype : BitVec 2) (rm rn : BitVec 5) (zeroBit : BitVec 1) (s : State)
    (ready : UserReady Form.fcmpe_float_aarch64_instrs_float_compare_uncond s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.fcmpe_float_aarch64_instrs_float_compare_uncond.mask =
      Form.fcmpe_float_aarch64_instrs_float_compare_uncond.value)
    (hft : fld word 22 2 = ftype) (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn) (hz : fld word 3 1 = zeroBit) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.fcmpe_float_aarch64_instrs_float_compare_uncond.seeIndex r) [.bInt .SEE]
        (cmpBody real (.uncond (zeroBit == 1#1)) true bti ftype rn rm)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 3 < segs.length := by change 3 < 16; decide
  let arm := segs[3].get ⟨19, by change 19 < 43; decide⟩
  have hp : word &&& 0xFF20FC17#32 = 0x1E202010#32 := pinned
  have hroute := decodeCertified (real := real) pc s 3 hseg none 273 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed4 : fld word 4 1 = 1#1 := sliceOfMask (lo := 4) (len := 1) hp (by decide)
  have opc : fld word 3 2 = 1#1 +++ zeroBit := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h4 := congrArg (fun w : BitVec 1 => w.getLsbD 0) fixed4
    have h3 := congrArg (fun w : BitVec 1 => w.getLsbD 0) hz
    simp only [fld, Sail.BitVec.slice, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] at h4 h3 ⊢
    rcases i with _ | i
    · simpa using h3
    · rcases i with _ | i
      · simpa using h4
      · omega
  rw [hroute]
  change decode_fcmpe_float_aarch64_instrs_float_compare_uncond (real := real)
    (fld word 3 2) (fld word 5 5) (fld word 16 5) (fld word 22 2) _ = _
  rw [opc, hrn, hrm, hft]
  let t : State := { s with regs := Register.SEE.set 273 s.regs }
  change decode_fcmpe_float_aarch64_instrs_float_compare_uncond (real := real)
    (1#1 +++ zeroBit) rn rm ftype t =
    (cmpBody real (.uncond (zeroBit == 1#1)) true bti ftype rn rm).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 273 []
  have validRun (fmt : Format) :
      (EodCases.eodW bti (program (real := real) (.uncond (zeroBit == 1#1)) fmt
        ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ true)).run t =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => execute (real := real) (.uncond (zeroBit == 1#1)) fmt
          ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ true) t :=
    (hEod.eod_bind bti _ _ t hb cfg.aarch64 cfg.aa64el0
      (execute_run (.uncond (zeroBit == 1#1)) fmt ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩
        true t cfg)).symm
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have zb : zeroBit = 0#1 ∨ zeroBit = 1#1 := by
    have hlt := zeroBit.isLt
    rcases (by omega : zeroBit.toNat = 0 ∨ zeroBit.toNat = 1) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  rcases zb with rfl | rfl <;> rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [cmpBody, Format.select, testRegs_run,
        hp16, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [validRun] | rw [invRun]
  all_goals
    unfold decode_fcmpe_float_aarch64_instrs_float_compare_uncond
    simp (config := { decide := true }) only [execute, Format.bits, nat, HaveFP16Ext, feature_run,
      hp16, Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure]
    first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_fccmp
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
    [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (ftype : BitVec 2) (rm : BitVec 5) (cond : BitVec 4) (rn : BitVec 5) (nzcv : BitVec 4)
    (s : State)
    (ready : UserReady Form.fccmp_float_aarch64_instrs_float_compare_cond s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.fccmp_float_aarch64_instrs_float_compare_cond.mask =
      Form.fccmp_float_aarch64_instrs_float_compare_cond.value)
    (hft : fld word 22 2 = ftype) (hrm : fld word 16 5 = rm)
    (hc : fld word 12 4 = cond) (hrn : fld word 5 5 = rn) (hnzcv : fld word 0 4 = nzcv) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.fccmp_float_aarch64_instrs_float_compare_cond.seeIndex r) [.bInt .SEE]
        (cmpBody real (.cond cond nzcv) false bti ftype rn rm)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 2 < segs.length := by change 2 < 16; decide
  let arm := segs[2].get ⟨30, by change 30 < 36; decide⟩
  have hp : word &&& 0xFF200C10#32 = 0x1E200400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 2 hseg none 248 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed4 : fld word 4 1 = 0#1 := sliceOfMask (lo := 4) (len := 1) hp (by decide)
  rw [hroute]
  change decode_fccmp_float_aarch64_instrs_float_compare_cond (real := real)
    (fld word 0 4) (fld word 4 1) (fld word 5 5) (fld word 12 4) (fld word 16 5)
    (fld word 22 2) _ = _
  rw [hnzcv, fixed4, hrn, hc, hrm, hft]
  let t : State := { s with regs := Register.SEE.set 248 s.regs }
  change decode_fccmp_float_aarch64_instrs_float_compare_cond (real := real)
    nzcv 0#1 rn cond rm ftype t =
    (cmpBody real (.cond cond nzcv) false bti ftype rn rm).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 248 []
  have validRun (fmt : Format) :
      (EodCases.eodW bti (program (real := real) (.cond cond nzcv) fmt
        ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ false)).run t =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => execute (real := real) (.cond cond nzcv) fmt
          ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ false) t :=
    (hEod.eod_bind bti _ _ t hb cfg.aarch64 cfg.aa64el0
      (execute_run (.cond cond nzcv) fmt ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩
        false t cfg)).symm
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [cmpBody, Format.select, testRegs_run,
        hp16, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [validRun] | rw [invRun]
  all_goals
    unfold decode_fccmp_float_aarch64_instrs_float_compare_cond
    simp (config := { decide := true }) only [execute, Format.bits, nat, HaveFP16Ext, feature_run,
      hp16, Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure]
    first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_fccmpe
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
    [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (ftype : BitVec 2) (rm : BitVec 5) (cond : BitVec 4) (rn : BitVec 5) (nzcv : BitVec 4)
    (s : State)
    (ready : UserReady Form.fccmpe_float_aarch64_instrs_float_compare_cond s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.fccmpe_float_aarch64_instrs_float_compare_cond.mask =
      Form.fccmpe_float_aarch64_instrs_float_compare_cond.value)
    (hft : fld word 22 2 = ftype) (hrm : fld word 16 5 = rm)
    (hc : fld word 12 4 = cond) (hrn : fld word 5 5 = rn) (hnzcv : fld word 0 4 = nzcv) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.fccmpe_float_aarch64_instrs_float_compare_cond.seeIndex r) [.bInt .SEE]
        (cmpBody real (.cond cond nzcv) true bti ftype rn rm)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 2 < segs.length := by change 2 < 16; decide
  let arm := segs[2].get ⟨31, by change 31 < 36; decide⟩
  have hp : word &&& 0xFF200C10#32 = 0x1E200410#32 := pinned
  have hroute := decodeCertified (real := real) pc s 2 hseg none 249 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed4 : fld word 4 1 = 1#1 := sliceOfMask (lo := 4) (len := 1) hp (by decide)
  rw [hroute]
  change decode_fccmpe_float_aarch64_instrs_float_compare_cond (real := real)
    (fld word 0 4) (fld word 4 1) (fld word 5 5) (fld word 12 4) (fld word 16 5)
    (fld word 22 2) _ = _
  rw [hnzcv, fixed4, hrn, hc, hrm, hft]
  let t : State := { s with regs := Register.SEE.set 249 s.regs }
  change decode_fccmpe_float_aarch64_instrs_float_compare_cond (real := real)
    nzcv 1#1 rn cond rm ftype t =
    (cmpBody real (.cond cond nzcv) true bti ftype rn rm).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 249 []
  have validRun (fmt : Format) :
      (EodCases.eodW bti (program (real := real) (.cond cond nzcv) fmt
        ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ true)).run t =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => execute (real := real) (.cond cond nzcv) fmt
          ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ true) t :=
    (hEod.eod_bind bti _ _ t hb cfg.aarch64 cfg.aa64el0
      (execute_run (.cond cond nzcv) fmt ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩
        true t cfg)).symm
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [cmpBody, Format.select, testRegs_run,
        hp16, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [validRun] | rw [invRun]
  all_goals
    unfold decode_fccmpe_float_aarch64_instrs_float_compare_cond
    simp (config := { decide := true }) only [execute, Format.bits, nat, HaveFP16Ext, feature_run,
      hp16, Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure]
    first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

end IsaWitness.ModelIface.Decode.FormsStep.ScalarFpCompare
