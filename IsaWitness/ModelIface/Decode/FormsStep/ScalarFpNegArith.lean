/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.ScalarFpArith
public import IsaWitness.ModelIface.Decode.FormsStep.ScalarFpSign

/-!
# `FormsStep` for `ScalarFP` negated arithmetic: `FMSUB`, `FNMADD`, `FNMSUB`, `FNMUL` (D963)
-/

@[expose] public noncomputable section
open Sail Sail.SailReal Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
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
open IsaWitness.ModelIface.Decode.FormsStep.FpRealLaws
open IsaWitness.ModelIface.Decode.FormsStep.FpBounds
open IsaWitness.ModelIface.Decode.FormsStep.FpRound
open IsaWitness.ModelIface.Decode.FormsStep.FpUnpackBounds
open IsaWitness.ModelIface.Decode.FormsStep.FpArithValue
open IsaWitness.ModelIface.Decode.FormsStep.ScalarFpArith
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.ScalarFpNegArith
variable [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
variable [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
variable [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
variable [hVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]

variable {real : Type} [SailReal real] [SailReal.Laws real]

def fusedModel (fmt : Format) (negN negA : Bool) (d n m a : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_float_arithmetic_mul_add_sub (real := real)
    a.val d.val fmt.bits m.val n.val negN negA

def mulModel (fmt : Format) (d n m : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_float_arithmetic_mul_product (real := real) d.val fmt.bits m.val n.val true

variable {real : Type} [SailReal real] [SailReal.Laws real]

private theorem lower_value {α : Type} (v : Effects α) (raw : SailM α)
    (next : α → SailM Unit) (lowered : α → Prog)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) (exactValue : v.sail s = raw s)
    (exactNext : ∀ a t, ReadyBtiStep.ExecutionConfig t.regs → next a t = (lowered a).run t) :
    EStateM.bind raw next s = (v.lower lowered).run s := by
  rw [Effects.lower_run _ _ _ cfg]
  simp only [EStateM.bind, exactValue]
  cases ran : raw s with
  | error e t => rfl
  | ok a t =>
    exact exactNext a t (Effects.ready_of_sail_ok v s cfg a t (exactValue.trans ran))

private def negateModel (fmt : Format) (enabled : Bool) (operand : BitVec fmt.bits) : SailM (BitVec
  fmt.bits) :=
  if enabled then FPNeg (real := real) operand else pure operand

def negateProg (fmt : Format) (enabled : Bool) (operand : BitVec fmt.bits)
    (next : BitVec fmt.bits → Prog) : Prog :=
  if enabled then .peek fpcrAt (fun ctrl => (ScalarFpSign.value real true fmt operand ctrl).lower
    next)
  else next operand

omit [SailReal.Laws real] in
private theorem negate_run (fmt : Format) (enabled : Bool) (operand : BitVec fmt.bits)
    (next : BitVec fmt.bits → SailM Unit) (lowered : BitVec fmt.bits → Prog)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (exactNext : ∀ a t, ReadyBtiStep.ExecutionConfig t.regs → next a t = (lowered a).run t) :
    EStateM.bind (negateModel (real := real) fmt enabled operand) next s =
      (negateProg (real := real) fmt enabled operand lowered).run s := by
  cases enabled
  · exact exactNext operand s cfg
  · exact lower_value (ScalarFpSign.value real true fmt operand (fpcrAt s.regs)) _ _ _ s cfg
      (ScalarFpSign.value_run real true fmt operand s cfg) exactNext

private def finishModel (fmt : Format) (d : Fin 32) (seed : BitVec 128)
    (value : BitVec fmt.bits) : SailM Unit := do
  let final ← Elem_set seed 0 fmt.bits value
  V_set d.val 128 final

private def fusedModelCore (fmt : Format) (negN negA : Bool) (d : Fin 32)
    (a n m : BitVec fmt.bits) (fpcr : BitVec 64) (seed : BitVec 128) : SailM Unit := do
  let a ← negateModel (real := real) fmt negA a
  let n ← negateModel (real := real) fmt negN n
  let out ← FPMulAdd (real := real) a n m fpcr
  finishModel fmt d seed out

def fusedProgCore (fmt : Format) (negN negA : Bool) (d : Fin 32)
    (a n m : BitVec fmt.bits) (fpcr : BitVec 64) (seed : BitVec 128) : Prog :=
  negateProg (real := real) fmt negA a (fun a =>
    negateProg (real := real) fmt negN n (fun n =>
      (fpMulAdd (real := real) fmt a n m fpcr true).lower (finish fmt d seed)))

private theorem fusedCore_run (fmt : Format) (negN negA : Bool) (d : Fin 32)
    (a n m : BitVec fmt.bits) (fpcr : BitVec 64) (seed : BitVec 128)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    fusedModelCore (real := real) fmt negN negA d a n m fpcr seed s =
      (fusedProgCore (real := real) fmt negN negA d a n m fpcr seed).run s := by
  unfold fusedModelCore fusedProgCore
  apply negate_run _ _ _ _ _ _ cfg
  intro a t tCfg
  apply negate_run _ _ _ _ _ _ tCfg
  intro n u uCfg
  exact lower_value (fpMulAdd (real := real) fmt a n m fpcr true) _ _ _ u uCfg
    (congrFun (fpMulAdd_default_sail fmt a n m fpcr) u)
    (fun out v vCfg => (finish_run fmt d seed out v vCfg).symm)

private def mulModelCore (fmt : Format) (d : Fin 32) (n m : BitVec fmt.bits)
    (fpcr : BitVec 64) (seed : BitVec 128) : SailM Unit := do
  let product ← FPMul (real := real) n m fpcr
  let out ← negateModel (real := real) fmt true product
  finishModel fmt d seed out

def mulProgCore (fmt : Format) (d : Fin 32) (n m : BitVec fmt.bits)
    (fpcr : BitVec 64) (seed : BitVec 128) : Prog :=
  (fpMul (real := real) fmt n m fpcr).lower (fun out =>
    negateProg (real := real) fmt true out (finish fmt d seed))

private theorem mulCore_run (fmt : Format) (d : Fin 32) (n m : BitVec fmt.bits) (fpcr : BitVec 64)
    (seed : BitVec 128) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    mulModelCore (real := real) fmt d n m fpcr seed s =
      (mulProgCore (real := real) fmt d n m fpcr seed).run s := by
  unfold mulModelCore mulProgCore
  apply lower_value _ _ _ _ _ cfg (congrFun (fpMul_sail fmt n m fpcr) s)
  intro product t tCfg
  exact negate_run fmt true product _ _ t tCfg
    (fun out v vCfg => (finish_run fmt d seed out v vCfg).symm)

private def bodyModel {α : Type} (src : Fin 32) (operands : Regs → α)
    (core : α → BitVec 64 → BitVec 128 → SailM Unit) : SailM Unit := do
  CheckFPEnabled64 ()
  let s ← get
  let ctrl := fpcrAt s.regs
  let merge ← IsMerging ctrl
  let seed ← if merge then V_read src.val 128 else pure (Zeros (n := 128))
  core (operands s.regs) ctrl seed

def bodyProg {α : Type} (src : Fin 32) (operands : Regs → α)
    (core : α → BitVec 64 → BitVec 128 → Prog) : Prog :=
  checkFpen (.peek operands (fun a => .peek fpcrAt (fun ctrl =>
    askMerging (fun _ => ctrl) (fun merge =>
      if merge then .peek (SimdReg.readV src 128) (core a ctrl) else core a ctrl 0#128))))

private theorem body_run {α : Type} (src : Fin 32) (operands : Regs → α)
    (core : α → BitVec 64 → BitVec 128 → SailM Unit) (lowered : α → BitVec 64 → BitVec 128 → Prog)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (exactCore : ∀ a ctrl seed t, ReadyBtiStep.ExecutionConfig t.regs → core a ctrl seed t =
      (lowered a ctrl seed).run t) :
    bodyModel src operands core s = (bodyProg src operands lowered).run s := by
  rw [bodyProg, ← hSA.checkFpen_run _ s cfg.el0 cfg.noAArch32Above cfg.aa64el0]
  cases checked : AArch64_CheckFPEnabled () s with
  | error err t => simp only [bodyModel, CheckFPEnabled64, Bind.bind, EStateM.bind, checked]
  | ok u t =>
    have kept := hSA.checkFPEnabled_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 checked
    have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [kept]
    let ctrl := fpcrAt t.regs
    let next := BtiStep.bumpsState (mergePlan ctrl t.regs).2 t
    have same : next.regs = t.regs := bumpsState_regs _ _
    have cfgNext : ReadyBtiStep.ExecutionConfig next.regs := by rwa [same]
    have merged := merging_run ctrl t cfgT
    have read := readV_run src 128 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) next
    dsimp only [next] at read
    simp only [bodyModel, CheckFPEnabled64, Bind.bind, EStateM.bind, checked, get, getThe,
      MonadStateOf.get,
      EStateM.get, Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, show
        fpcrAt t.regs = ctrl from rfl, merged, askMerging_run]
    generalize (mergePlan ctrl t.regs).1 = merge
    cases merge <;> simp only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte, EStateM.bind,
      read, Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, Pure.pure,
        EStateM.pure, Zeros] <;>
      exact exactCore _ _ _ next cfgNext

def fusedProgram (fmt : Format) (negN negA : Bool) (d n m a : Fin 32) : Prog :=
  bodyProg a (fusedOperands fmt a n m) (fun args ctrl seed =>
    fusedProgCore (real := real) fmt negN negA d args.1 args.2.1 args.2.2 ctrl seed)

def mulProgram (fmt : Format) (d n m : Fin 32) : Prog :=
  bodyProg n (binaryOperands fmt n m) (fun args ctrl seed =>
    mulProgCore (real := real) fmt d args.1 args.2 ctrl seed)

omit [SailReal.Laws real] in
private theorem fused_source (fmt : Format) (negN negA : Bool) (d n m a : Fin 32)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    fusedModel (real := real) fmt negN negA d n m a s =
      bodyModel a (fusedOperands fmt a n m) (fun args ctrl seed =>
        fusedModelCore (real := real) fmt negN negA d args.1 args.2.1 args.2.2 ctrl seed) s := by
  unfold fusedModel execute_aarch64_instrs_float_arithmetic_mul_add_sub bodyModel CheckFPEnabled64
  simp only [map_eq_pure_bind, bind_assoc, pure_bind, bind_pure, Sail.BitVec.castWidth_eq]
  cases checked : AArch64_CheckFPEnabled () s with
  | error e t => simp only [Bind.bind, EStateM.bind, checked]
  | ok u t =>
    have same := hSA.checkFPEnabled_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 checked
    have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [same]
    let ctrl := fpcrAt t.regs
    let plan := mergePlan ctrl t.regs
    let mid := BtiStep.bumpsState plan.2 t
    have merged : IsMerging ctrl t = .ok plan.1 mid := merging_run ctrl t cfgT
    have read := readV_run a 128 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) mid
    simp only [Bind.bind, EStateM.bind, checked, get, getThe, MonadStateOf.get, EStateM.get,
      Functor.map, EStateM.map, Sail.BitVec.castWidth_eq, fpcr_read_run, binaryOperands,
        fusedOperands,
      readV_run a fmt.bits fmt.legal t, readV_run n fmt.bits fmt.legal t, readV_run m fmt.bits
        fmt.legal t,
      show fpcrAt t.regs = ctrl from rfl, merged]
    cases merge : plan.1 <;>
      simp only [merge, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, read, pure, EStateM.pure,
        Zeros, fusedModelCore, negateModel, finishModel, Bind.bind, EStateM.bind,
        Functor.map, EStateM.map, Sail.BitVec.castWidth_eq] <;> rfl

omit [SailReal.Laws real] in
private theorem mul_source (fmt : Format) (d n m : Fin 32)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    mulModel (real := real) fmt d n m s =
      bodyModel n (binaryOperands fmt n m) (fun args ctrl seed =>
        mulModelCore (real := real) fmt d args.1 args.2 ctrl seed) s := by
  unfold mulModel execute_aarch64_instrs_float_arithmetic_mul_product bodyModel CheckFPEnabled64
  simp only [map_eq_pure_bind, bind_assoc, pure_bind, bind_pure, Sail.BitVec.castWidth_eq]
  cases checked : AArch64_CheckFPEnabled () s with
  | error e t => simp only [Bind.bind, EStateM.bind, checked]
  | ok u t =>
    have same := hSA.checkFPEnabled_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 checked
    have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [same]
    let ctrl := fpcrAt t.regs
    let plan := mergePlan ctrl t.regs
    let mid := BtiStep.bumpsState plan.2 t
    have merged : IsMerging ctrl t = .ok plan.1 mid := merging_run ctrl t cfgT
    have read := readV_run n 128 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) mid
    simp only [Bind.bind, EStateM.bind, checked, get, getThe, MonadStateOf.get, EStateM.get,
      Functor.map, EStateM.map, Sail.BitVec.castWidth_eq, fpcr_read_run, binaryOperands,
        fusedOperands,
      readV_run n fmt.bits fmt.legal t, readV_run m fmt.bits fmt.legal t,
      show fpcrAt t.regs = ctrl from rfl, merged]
    cases merge : plan.1 <;>
      simp only [merge, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, read, pure, EStateM.pure,
        Zeros, mulModelCore, negateModel, finishModel, Bind.bind, EStateM.bind,
        Functor.map, EStateM.map, Sail.BitVec.castWidth_eq] <;> rfl

theorem fusedProgram_run (fmt : Format) (negN negA : Bool) (d n m a : Fin 32)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    fusedModel (real := real) fmt negN negA d n m a s =
      (fusedProgram (real := real) fmt negN negA d n m a).run s := by
  rw [fused_source _ _ _ _ _ _ _ _ cfg, fusedProgram]
  exact body_run _ _ _ _ s cfg (fun args => fusedCore_run fmt negN negA d args.1 args.2.1 args.2.2)

theorem mulProgram_run (fmt : Format) (d n m : Fin 32) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    mulModel (real := real) fmt d n m s = (mulProgram (real := real) fmt d n m).run s := by
  rw [mul_source _ _ _ _ _ cfg, mulProgram]
  exact body_run _ _ _ _ s cfg (fun args => mulCore_run fmt d args.1 args.2)
theorem step_fmsub
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (ftype : BitVec 2) (rm ra rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.fmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.fmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub.mask =
      Form.fmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub.value)
    (hft : fld word 22 2 = ftype) (hrm : fld word 16 5 = rm)
    (hra : fld word 10 5 = ra) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs
        (fun _ r => Register.SEE.set
        Form.fmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub.seeIndex r) [.bInt .SEE]
        (arithBody bti ftype (fun fmt => fusedProgram (real := real) fmt true false
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩
          ⟨ra.toNat, ra.isLt⟩))).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 5 < segs.length := by change 5 < 16; decide
  let arm := segs[5].get ⟨8, by change 8 < 37; decide⟩
  have hp : word &&& 0xFF208000#32 = 0x1F008000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 5 hseg none 346 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed15 : fld word 15 1 = 1#1 := sliceOfMask (lo := 15) (len := 1) hp (by decide)
  have fixed21 : fld word 21 1 = 0#1 := sliceOfMask (lo := 21) (len := 1) hp (by decide)
  rw [hroute]
  change decode_fmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 10 5) (fld word 15 1) (fld word 16 5)
    (fld word 21 1) (fld word 22 2) _ = _
  rw [hrd, hrn, hra, fixed15, hrm, fixed21, hft]
  let t : State := { s with regs := Register.SEE.set 346 s.regs }
  change decode_fmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub (real :=
    real) rd rn ra 1#1 rm 0#1 ftype t =
    (arithBody bti ftype (fun fmt => fusedProgram (real := real) fmt true false
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩
      ⟨ra.toNat, ra.isLt⟩)).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 346 []
  have validRun (fmt : Format) :
      (EodCases.eodW bti (fusedProgram (real := real) fmt true false
        ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩
        ⟨ra.toNat, ra.isLt⟩)).run t =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => fusedModel (real := real) fmt true false
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩
          ⟨ra.toNat, ra.isLt⟩) t :=
    (hEod.eod_bind bti _ _ t hb cfg.aarch64 cfg.aa64el0
      (fusedProgram_run fmt true false ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
        ⟨rm.toNat, rm.isLt⟩ ⟨ra.toNat, ra.isLt⟩ t cfg)).symm
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [arithBody, Format.select, testRegs_run,
        hp16, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [validRun] | rw [invRun]
  all_goals
    unfold decode_fmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub
    simp (config := { decide := true }) only [fusedModel, Format.bits, nat, HaveFP16Ext,
      feature_run, hp16, Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure]
    first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_fnmadd
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (ftype : BitVec 2) (rm ra rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.fnmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.fnmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub.mask =
      Form.fnmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub.value)
    (hft : fld word 22 2 = ftype) (hrm : fld word 16 5 = rm)
    (hra : fld word 10 5 = ra) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs
        (fun _ r => Register.SEE.set
        Form.fnmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub.seeIndex r) [.bInt .SEE]
        (arithBody bti ftype (fun fmt => fusedProgram (real := real) fmt true true
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩
          ⟨ra.toNat, ra.isLt⟩))).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 5 < segs.length := by change 5 < 16; decide
  let arm := segs[5].get ⟨9, by change 9 < 37; decide⟩
  have hp : word &&& 0xFF208000#32 = 0x1F200000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 5 hseg none 347 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed15 : fld word 15 1 = 0#1 := sliceOfMask (lo := 15) (len := 1) hp (by decide)
  have fixed21 : fld word 21 1 = 1#1 := sliceOfMask (lo := 21) (len := 1) hp (by decide)
  rw [hroute]
  change decode_fnmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 10 5) (fld word 15 1) (fld word 16 5)
    (fld word 21 1) (fld word 22 2) _ = _
  rw [hrd, hrn, hra, fixed15, hrm, fixed21, hft]
  let t : State := { s with regs := Register.SEE.set 347 s.regs }
  change decode_fnmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub (real :=
    real) rd rn ra 0#1 rm 1#1 ftype t =
    (arithBody bti ftype (fun fmt => fusedProgram (real := real) fmt true true
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩
      ⟨ra.toNat, ra.isLt⟩)).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 347 []
  have validRun (fmt : Format) :
      (EodCases.eodW bti (fusedProgram (real := real) fmt true true
        ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩
        ⟨ra.toNat, ra.isLt⟩)).run t =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => fusedModel (real := real) fmt true true
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩
          ⟨ra.toNat, ra.isLt⟩) t :=
    (hEod.eod_bind bti _ _ t hb cfg.aarch64 cfg.aa64el0
      (fusedProgram_run fmt true true ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
        ⟨rm.toNat, rm.isLt⟩ ⟨ra.toNat, ra.isLt⟩ t cfg)).symm
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [arithBody, Format.select, testRegs_run,
        hp16, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [validRun] | rw [invRun]
  all_goals
    unfold decode_fnmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub
    simp (config := { decide := true }) only [fusedModel, Format.bits, nat, HaveFP16Ext,
      feature_run, hp16, Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure]
    first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_fnmsub
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (ftype : BitVec 2) (rm ra rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.fnmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.fnmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub.mask =
      Form.fnmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub.value)
    (hft : fld word 22 2 = ftype) (hrm : fld word 16 5 = rm)
    (hra : fld word 10 5 = ra) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs
        (fun _ r => Register.SEE.set
        Form.fnmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub.seeIndex r) [.bInt .SEE]
        (arithBody bti ftype (fun fmt => fusedProgram (real := real) fmt false true
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩
          ⟨ra.toNat, ra.isLt⟩))).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 5 < segs.length := by change 5 < 16; decide
  let arm := segs[5].get ⟨10, by change 10 < 37; decide⟩
  have hp : word &&& 0xFF208000#32 = 0x1F208000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 5 hseg none 348 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed15 : fld word 15 1 = 1#1 := sliceOfMask (lo := 15) (len := 1) hp (by decide)
  have fixed21 : fld word 21 1 = 1#1 := sliceOfMask (lo := 21) (len := 1) hp (by decide)
  rw [hroute]
  change decode_fnmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 10 5) (fld word 15 1) (fld word 16 5)
    (fld word 21 1) (fld word 22 2) _ = _
  rw [hrd, hrn, hra, fixed15, hrm, fixed21, hft]
  let t : State := { s with regs := Register.SEE.set 348 s.regs }
  change decode_fnmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub (real :=
    real) rd rn ra 1#1 rm 1#1 ftype t =
    (arithBody bti ftype (fun fmt => fusedProgram (real := real) fmt false true
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩
      ⟨ra.toNat, ra.isLt⟩)).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 348 []
  have validRun (fmt : Format) :
      (EodCases.eodW bti (fusedProgram (real := real) fmt false true
        ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩
        ⟨ra.toNat, ra.isLt⟩)).run t =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => fusedModel (real := real) fmt false true
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩
          ⟨ra.toNat, ra.isLt⟩) t :=
    (hEod.eod_bind bti _ _ t hb cfg.aarch64 cfg.aa64el0
      (fusedProgram_run fmt false true ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
        ⟨rm.toNat, rm.isLt⟩ ⟨ra.toNat, ra.isLt⟩ t cfg)).symm
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [arithBody, Format.select, testRegs_run,
        hp16, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [validRun] | rw [invRun]
  all_goals
    unfold decode_fnmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub
    simp (config := { decide := true }) only [fusedModel, Format.bits, nat, HaveFP16Ext,
      feature_run, hp16, Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure]
    first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_fnmul
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (ftype : BitVec 2) (rm rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.fnmul_float_aarch64_instrs_float_arithmetic_mul_product s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.fnmul_float_aarch64_instrs_float_arithmetic_mul_product.mask =
      Form.fnmul_float_aarch64_instrs_float_arithmetic_mul_product.value)
    (hft : fld word 22 2 = ftype) (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.fnmul_float_aarch64_instrs_float_arithmetic_mul_product.seeIndex r) [.bInt .SEE]
        (arithBody bti ftype (fun fmt => mulProgram (real := real) fmt
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩))).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 7 < segs.length := by change 7 < 16; decide
  let arm := segs[7].get ⟨1, by change 1 < 40; decide⟩
  have hp : word &&& 0xFF20FC00#32 = 0x1E208800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 7 hseg none 411 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed15 : fld word 15 1 = 1#1 := sliceOfMask (lo := 15) (len := 1) hp (by decide)
  rw [hroute]
  change decode_fnmul_float_aarch64_instrs_float_arithmetic_mul_product (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 15 1) (fld word 16 5) (fld word 22 2) _ = _
  rw [hrd, hrn, fixed15, hrm, hft]
  let t : State := { s with regs := Register.SEE.set 411 s.regs }
  change decode_fnmul_float_aarch64_instrs_float_arithmetic_mul_product (real := real)
    rd rn 1#1 rm ftype t =
    (arithBody bti ftype (fun fmt => mulProgram (real := real) fmt
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 411 []
  have validRun (fmt : Format) :
      (EodCases.eodW bti (mulProgram (real := real) fmt
        ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)).run t =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => mulModel (real := real) fmt
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩) t :=
    (hEod.eod_bind bti _ _ t hb cfg.aarch64 cfg.aa64el0
      (mulProgram_run fmt ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
        ⟨rm.toNat, rm.isLt⟩ t cfg)).symm
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [arithBody, Format.select, testRegs_run,
        hp16, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [validRun] | rw [invRun]
  all_goals
    unfold decode_fnmul_float_aarch64_instrs_float_arithmetic_mul_product
    simp (config := { decide := true }) only [mulModel, Format.bits, nat, HaveFP16Ext,
      feature_run, hp16, Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure]
    first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

end IsaWitness.ModelIface.Decode.FormsStep.ScalarFpNegArith
