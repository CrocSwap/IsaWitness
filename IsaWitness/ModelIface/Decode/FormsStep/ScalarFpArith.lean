/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.FpArithValue

/-!
# `FormsStep` for `ScalarFP` arithmetic forms: `FADD`, `FSUB`, `FMUL`, `FDIV`, `FMADD` (D963)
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
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.ScalarFpArith
variable [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
variable [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
variable [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
variable [hVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]

def faddProg (real : Type) [SailReal real] [SailReal.Laws real] (fmt : Format)
    (d n m : Fin 32) : Prog :=
  calculation fmt d n (binaryOperands fmt n m) (fun args ctrl => fpAdd (real :=
    real) fmt args.1 args.2 ctrl true)

def fsubProg (real : Type) [SailReal real] [SailReal.Laws real] (fmt : Format)
    (d n m : Fin 32) : Prog :=
  calculation fmt d n (binaryOperands fmt n m) (fun args ctrl => fpSub (real :=
    real) fmt args.1 args.2 ctrl true)

def fmulProg (real : Type) [SailReal real] [SailReal.Laws real] (fmt : Format)
    (d n m : Fin 32) : Prog :=
  calculation fmt d n (binaryOperands fmt n m) (fun args ctrl => fpMul (real :=
    real) fmt args.1 args.2 ctrl)

def fdivProg (real : Type) [SailReal real] [SailReal.Laws real] (fmt : Format)
    (d n m : Fin 32) : Prog :=
  calculation fmt d n (binaryOperands fmt n m) (fun args ctrl => fpDiv (real :=
    real) fmt args.1 args.2 ctrl)

def fmaddProg (real : Type) [SailReal real] [SailReal.Laws real] (fmt : Format)
    (d n m a : Fin 32) : Prog :=
  calculation fmt d a (fusedOperands fmt a n m)
    (fun args ctrl => fpMulAdd (real := real) fmt args.1 args.2.1 args.2.2 ctrl true)

def arithBody (bti : Bool) (ftype : BitVec 2) (body : Format → Prog) : Prog :=
  match Format.select ftype with
  | none => eodInvalid bti
  | some .half => testRegs (fun r => featureAt r .FEAT_FP16)
      (EodCases.eodW bti (body .half)) (eodInvalid bti)
  | some .single => EodCases.eodW bti (body .single)
  | some .double => EodCases.eodW bti (body .double)

private def fusedShell (real : Type) [SailReal real] (fmt : Format) (d n m a : Fin 32)
    (operation : BitVec fmt.bits → BitVec fmt.bits → BitVec fmt.bits → BitVec 64 → SailM (BitVec
      fmt.bits)) :
    SailM Unit := do
  let esize := fmt.bits
  let op1_neg := false
  let opa_neg := false
  (CheckFPEnabled64 ())
  let operanda ← (( do ((Sail.BitVec.castWidth ) <$> (V_read a.val esize)) ) : SailM (BitVec esize)
    )
  let operand1 ← (( do ((Sail.BitVec.castWidth ) <$> (V_read n.val esize)) ) : SailM (BitVec esize)
    )
  let operand2 ← (( do ((Sail.BitVec.castWidth ) <$> (V_read m.val esize)) ) : SailM (BitVec esize)
    )
  let fpcr ← (( do (FPCR_read ()) ) : SailM FPCRType )
  let merge ← (( do (IsMerging fpcr) ) : SailM Bool )
  let result ← (( do
    if (merge : Bool)
    then
      (do
        (V_read a.val 128))
    else (pure ((Zeros (n := 128)))) ) : SailM (BitVec 128) )
  let operanda ← (( do
    if (opa_neg : Bool)
    then
      (do
        (FPNeg (real := real) operanda))
    else (pure (operanda)) ) : SailM (BitVec esize) )
  let operand1 ← (( do
    if (op1_neg : Bool)
    then
      (do
        (FPNeg (real := real) operand1))
    else (pure (operand1)) ) : SailM (BitVec esize) )
  let w__3 ← (( do (operation operanda operand1 operand2 fpcr) ) : SailM (BitVec esize) )
  let w__4 ← (( do
    ((Sail.BitVec.castWidth ) <$> (Elem_set result 0 esize (Sail.BitVec.castWidth w__3))) ) : SailM
    (BitVec 128) )
  let result := (w__4 : (BitVec 128))
  (V_set d.val 128 result)

private theorem fadd_shell (real : Type) [SailReal real] (fmt : Format)
    (d n m : Fin 32) (s : State) (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    (execute_aarch64_instrs_float_arithmetic_add_sub (real :=
      real) d.val fmt.bits m.val n.val false) s =
      calculationModel fmt d n (binaryOperands fmt n m)
        (fun args ctrl => FPAdd args.1 args.2 ctrl) s := by
  unfold execute_aarch64_instrs_float_arithmetic_add_sub calculationModel CheckFPEnabled64
  cases check : AArch64_CheckFPEnabled () s with
  | error e t => simp only [Bind.bind, EStateM.bind, check]
  | ok checked t =>
    cases checked
    simp only [map_eq_pure_bind, bind_assoc, pure_bind, bind_pure]
    have same := hSA.checkFPEnabled_regs s t ready.el0 ready.noAArch32Above ready.aa64el0 check
    have tReady : ReadyBtiStep.ExecutionConfig t.regs := by rwa [same]
    simp only [Bind.bind, EStateM.bind, check, get, getThe, MonadStateOf.get, EStateM.get,
      Functor.map, EStateM.map, Sail.BitVec.castWidth_eq, fpcr_read_run, binaryOperands,
      fusedOperands, readV_run n fmt.bits fmt.legal t,
      readV_run m fmt.bits fmt.legal t, Bool.false_eq_true, ↓reduceIte,
      Pure.pure, EStateM.pure, Zeros]
    let plan := mergePlan (fpcrAt t.regs) t.regs
    let mid := BtiStep.bumpsState plan.2 t
    have midSame : mid.regs = t.regs := bumpsState_regs _ _
    have merged : IsMerging (fpcrAt t.regs) t = .ok plan.1 mid :=
      merging_run _ t tReady
    have read : V_read n.val 128 mid = .ok (SimdReg.readV n 128 mid.regs) mid :=
      readV_run n 128 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) mid
    cases choice : plan.1 <;>
      simp only [accumulateModel, Bind.bind, EStateM.bind, merged, choice, read, fpcr_read_run,
        midSame, Bool.false_eq_true, ↓reduceIte, Pure.pure, EStateM.pure, Zeros]
    all_goals
      have insert (seed : BitVec 128) (value : BitVec fmt.bits) (out : State) :
          Elem_set seed (0 : Int) fmt.bits value out =
            .ok (VectorLanes.insert seed 0 fmt.bits value) out :=
        insert_run seed 0 fmt.bits value (by simpa only [Nat.zero_add,
          Nat.one_mul] using fmt.fits) out
      generalize FPAdd (SimdReg.readV n fmt.bits t.regs) (SimdReg.readV m fmt.bits t.regs) (fpcrAt
        t.regs) mid = computed
      cases computed <;> simp only [insert, Sail.BitVec.castWidth_eq]



private theorem fsub_shell (real : Type) [SailReal real] (fmt : Format)
    (d n m : Fin 32) (s : State) (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    (execute_aarch64_instrs_float_arithmetic_add_sub (real :=
      real) d.val fmt.bits m.val n.val true) s =
      calculationModel fmt d n (binaryOperands fmt n m)
        (fun args ctrl => FPSub args.1 args.2 ctrl) s := by
  unfold execute_aarch64_instrs_float_arithmetic_add_sub calculationModel CheckFPEnabled64
  cases check : AArch64_CheckFPEnabled () s with
  | error e t => simp only [Bind.bind, EStateM.bind, check]
  | ok checked t =>
    cases checked
    simp only [map_eq_pure_bind, bind_assoc, pure_bind, bind_pure]
    have same := hSA.checkFPEnabled_regs s t ready.el0 ready.noAArch32Above ready.aa64el0 check
    have tReady : ReadyBtiStep.ExecutionConfig t.regs := by rwa [same]
    simp only [Bind.bind, EStateM.bind, check, get, getThe, MonadStateOf.get, EStateM.get,
      Functor.map, EStateM.map, Sail.BitVec.castWidth_eq, fpcr_read_run, binaryOperands,
      fusedOperands, readV_run n fmt.bits fmt.legal t,
      readV_run m fmt.bits fmt.legal t, Bool.false_eq_true, ↓reduceIte,
      Pure.pure, EStateM.pure, Zeros]
    let plan := mergePlan (fpcrAt t.regs) t.regs
    let mid := BtiStep.bumpsState plan.2 t
    have midSame : mid.regs = t.regs := bumpsState_regs _ _
    have merged : IsMerging (fpcrAt t.regs) t = .ok plan.1 mid :=
      merging_run _ t tReady
    have read : V_read n.val 128 mid = .ok (SimdReg.readV n 128 mid.regs) mid :=
      readV_run n 128 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) mid
    cases choice : plan.1 <;>
      simp only [accumulateModel, Bind.bind, EStateM.bind, merged, choice, read, fpcr_read_run,
        midSame, Bool.false_eq_true, ↓reduceIte, Pure.pure, EStateM.pure, Zeros]
    all_goals
      have insert (seed : BitVec 128) (value : BitVec fmt.bits) (out : State) :
          Elem_set seed (0 : Int) fmt.bits value out =
            .ok (VectorLanes.insert seed 0 fmt.bits value) out :=
        insert_run seed 0 fmt.bits value (by simpa only [Nat.zero_add,
          Nat.one_mul] using fmt.fits) out
      generalize FPSub (SimdReg.readV n fmt.bits t.regs) (SimdReg.readV m fmt.bits t.regs) (fpcrAt
        t.regs) mid = computed
      cases computed <;> simp only [insert, Sail.BitVec.castWidth_eq]



private theorem fmul_shell (real : Type) [SailReal real] (fmt : Format)
    (d n m : Fin 32) (s : State) (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    (execute_aarch64_instrs_float_arithmetic_mul_product (real :=
      real) d.val fmt.bits m.val n.val false) s =
      calculationModel fmt d n (binaryOperands fmt n m)
        (fun args ctrl => FPMul args.1 args.2 ctrl) s := by
  unfold execute_aarch64_instrs_float_arithmetic_mul_product calculationModel CheckFPEnabled64
  cases check : AArch64_CheckFPEnabled () s with
  | error e t => simp only [Bind.bind, EStateM.bind, check]
  | ok checked t =>
    cases checked
    simp only [map_eq_pure_bind, bind_assoc, pure_bind, bind_pure]
    have same := hSA.checkFPEnabled_regs s t ready.el0 ready.noAArch32Above ready.aa64el0 check
    have tReady : ReadyBtiStep.ExecutionConfig t.regs := by rwa [same]
    simp only [Bind.bind, EStateM.bind, check, get, getThe, MonadStateOf.get, EStateM.get,
      Functor.map, EStateM.map, Sail.BitVec.castWidth_eq, fpcr_read_run, binaryOperands,
      fusedOperands, readV_run n fmt.bits fmt.legal t,
      readV_run m fmt.bits fmt.legal t, Bool.false_eq_true, ↓reduceIte,
      Pure.pure, EStateM.pure, Zeros]
    let plan := mergePlan (fpcrAt t.regs) t.regs
    let mid := BtiStep.bumpsState plan.2 t
    have midSame : mid.regs = t.regs := bumpsState_regs _ _
    have merged : IsMerging (fpcrAt t.regs) t = .ok plan.1 mid :=
      merging_run _ t tReady
    have read : V_read n.val 128 mid = .ok (SimdReg.readV n 128 mid.regs) mid :=
      readV_run n 128 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) mid
    cases choice : plan.1 <;>
      simp only [accumulateModel, Bind.bind, EStateM.bind, merged, choice, read, fpcr_read_run,
        midSame, Bool.false_eq_true, ↓reduceIte, Pure.pure, EStateM.pure, Zeros]
    all_goals
      have insert (seed : BitVec 128) (value : BitVec fmt.bits) (out : State) :
          Elem_set seed (0 : Int) fmt.bits value out =
            .ok (VectorLanes.insert seed 0 fmt.bits value) out :=
        insert_run seed 0 fmt.bits value (by simpa only [Nat.zero_add,
          Nat.one_mul] using fmt.fits) out
      generalize FPMul (SimdReg.readV n fmt.bits t.regs) (SimdReg.readV m fmt.bits t.regs) (fpcrAt
        t.regs) mid = computed
      cases computed <;> simp only [insert, Sail.BitVec.castWidth_eq]



private theorem fdiv_shell (real : Type) [SailReal real] (fmt : Format)
    (d n m : Fin 32) (s : State) (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    (execute_aarch64_instrs_float_arithmetic_div (real := real) d.val fmt.bits m.val n.val) s =
      calculationModel fmt d n (binaryOperands fmt n m)
        (fun args ctrl => FPDiv args.1 args.2 ctrl) s := by
  unfold execute_aarch64_instrs_float_arithmetic_div calculationModel CheckFPEnabled64
  cases check : AArch64_CheckFPEnabled () s with
  | error e t => simp only [Bind.bind, EStateM.bind, check]
  | ok checked t =>
    cases checked
    simp only [map_eq_pure_bind, bind_assoc, pure_bind, bind_pure]
    have same := hSA.checkFPEnabled_regs s t ready.el0 ready.noAArch32Above ready.aa64el0 check
    have tReady : ReadyBtiStep.ExecutionConfig t.regs := by rwa [same]
    simp only [Bind.bind, EStateM.bind, check, get, getThe, MonadStateOf.get, EStateM.get,
      Functor.map, EStateM.map, Sail.BitVec.castWidth_eq, fpcr_read_run, binaryOperands,
      fusedOperands, readV_run n fmt.bits fmt.legal t,
      readV_run m fmt.bits fmt.legal t, Bool.false_eq_true, ↓reduceIte,
      Pure.pure, EStateM.pure, Zeros]
    let plan := mergePlan (fpcrAt t.regs) t.regs
    let mid := BtiStep.bumpsState plan.2 t
    have midSame : mid.regs = t.regs := bumpsState_regs _ _
    have merged : IsMerging (fpcrAt t.regs) t = .ok plan.1 mid :=
      merging_run _ t tReady
    have read : V_read n.val 128 mid = .ok (SimdReg.readV n 128 mid.regs) mid :=
      readV_run n 128 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) mid
    cases choice : plan.1 <;>
      simp only [accumulateModel, Bind.bind, EStateM.bind, merged, choice, read, fpcr_read_run,
        midSame, Bool.false_eq_true, ↓reduceIte, Pure.pure, EStateM.pure, Zeros]
    all_goals
      have insert (seed : BitVec 128) (value : BitVec fmt.bits) (out : State) :
          Elem_set seed (0 : Int) fmt.bits value out =
            .ok (VectorLanes.insert seed 0 fmt.bits value) out :=
        insert_run seed 0 fmt.bits value (by simpa only [Nat.zero_add,
          Nat.one_mul] using fmt.fits) out
      generalize FPDiv (SimdReg.readV n fmt.bits t.regs) (SimdReg.readV m fmt.bits t.regs) (fpcrAt
        t.regs) mid = computed
      cases computed <;> simp only [insert, Sail.BitVec.castWidth_eq]



private theorem fusedShell_run (real : Type) [SailReal real] (fmt : Format) (d n m a : Fin 32)
    (operation : BitVec fmt.bits → BitVec fmt.bits → BitVec fmt.bits → BitVec 64 → SailM (BitVec
      fmt.bits))
    (s : State) (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    fusedShell real fmt d n m a operation s =
      calculationModel fmt d a (fusedOperands fmt a n m)
        (fun args ctrl => operation args.1 args.2.1 args.2.2 ctrl) s := by
  unfold fusedShell calculationModel CheckFPEnabled64
  cases check : AArch64_CheckFPEnabled () s with
  | error e t => simp only [Bind.bind, EStateM.bind, check]
  | ok checked t =>
    cases checked
    simp only [map_eq_pure_bind, bind_assoc, pure_bind, bind_pure]
    have same := hSA.checkFPEnabled_regs s t ready.el0 ready.noAArch32Above ready.aa64el0 check
    have tReady : ReadyBtiStep.ExecutionConfig t.regs := by rwa [same]
    simp only [Bind.bind, EStateM.bind, check, get, getThe, MonadStateOf.get, EStateM.get,
      Functor.map, EStateM.map, Sail.BitVec.castWidth_eq, fpcr_read_run, binaryOperands,
      fusedOperands, readV_run a fmt.bits fmt.legal t, readV_run n fmt.bits fmt.legal t,
      readV_run m fmt.bits fmt.legal t, Bool.false_eq_true, ↓reduceIte,
      Pure.pure, EStateM.pure, Zeros]
    let plan := mergePlan (fpcrAt t.regs) t.regs
    let mid := BtiStep.bumpsState plan.2 t
    have midSame : mid.regs = t.regs := bumpsState_regs _ _
    have merged : IsMerging (fpcrAt t.regs) t = .ok plan.1 mid :=
      merging_run _ t tReady
    have read : V_read a.val 128 mid = .ok (SimdReg.readV a 128 mid.regs) mid :=
      readV_run a 128 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) mid
    cases choice : plan.1 <;>
      simp only [accumulateModel, Bind.bind, EStateM.bind, merged, choice, read, fpcr_read_run,
        midSame, Bool.false_eq_true, ↓reduceIte, Pure.pure, EStateM.pure, Zeros]
    all_goals
      have insert (seed : BitVec 128) (value : BitVec fmt.bits) (out : State) :
          Elem_set seed (0 : Int) fmt.bits value out =
            .ok (VectorLanes.insert seed 0 fmt.bits value) out :=
        insert_run seed 0 fmt.bits value (by simpa only [Nat.zero_add,
          Nat.one_mul] using fmt.fits) out
      generalize operation (SimdReg.readV a fmt.bits t.regs) (SimdReg.readV n fmt.bits t.regs)
        (SimdReg.readV m fmt.bits t.regs) (fpcrAt t.regs) mid = computed
      cases computed <;> simp only [insert, Sail.BitVec.castWidth_eq]


private theorem fmadd_shell (real : Type) [SailReal real] (fmt : Format)
    (d n m a : Fin 32) (s : State) (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    (execute_aarch64_instrs_float_arithmetic_mul_add_sub (real :=
      real) a.val d.val fmt.bits m.val n.val false false) s =
      calculationModel fmt d a (fusedOperands fmt a n m)
        (fun args ctrl => FPMulAdd args.1 args.2.1 args.2.2 ctrl) s := by
  exact fusedShell_run real fmt d n m a FPMulAdd s ready

theorem step_fadd
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (ftype : BitVec 2) (rm rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.fadd_float_aarch64_instrs_float_arithmetic_add_sub s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.fadd_float_aarch64_instrs_float_arithmetic_add_sub.mask =
      Form.fadd_float_aarch64_instrs_float_arithmetic_add_sub.value)
    (hft : fld word 22 2 = ftype) (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.fadd_float_aarch64_instrs_float_arithmetic_add_sub.seeIndex r) [.bInt .SEE]
        (arithBody bti ftype (fun fmt => faddProg real fmt ⟨rd.toNat, rd.isLt⟩
          ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩))).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 2 < segs.length := by change 2 < 16; decide
  let arm := segs[2].get ⟨25, by change 25 < 36; decide⟩
  have hp : word &&& 0xFF20FC00#32 = 0x1E202800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 2 hseg none 243 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 1 = 0#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  rw [hroute]
  change decode_fadd_float_aarch64_instrs_float_arithmetic_add_sub (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 16 5) (fld word 22 2) _ = _
  rw [hrd, hrn, fixed12, hrm, hft]
  let t : State := { s with regs := Register.SEE.set 243 s.regs }
  change decode_fadd_float_aarch64_instrs_float_arithmetic_add_sub (real := real) rd rn 0#1 rm
    ftype t = (arithBody bti ftype (fun fmt => faddProg real fmt ⟨rd.toNat, rd.isLt⟩
      ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 243 []
  have validRun (fmt : Format) :
      (EodCases.eodW bti (faddProg real fmt ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
        ⟨rm.toNat, rm.isLt⟩)).run t =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => execute_aarch64_instrs_float_arithmetic_add_sub (real := real)
          rd.toNat fmt.bits rm.toNat rn.toNat false) t := by
    refine (hEod.eod_bind bti _ _ t hb cfg.aarch64 cfg.aa64el0 ?_).symm
    rw [faddProg, calculation_run _ _ _ _ _ t cfg]
    simp only [fpAdd_sail]
    exact fadd_shell real fmt ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ t cfg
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
    unfold decode_fadd_float_aarch64_instrs_float_arithmetic_add_sub
    simp (config := { decide := true }) only [Format.bits, nat, HaveFP16Ext, feature_run, hp16,
      Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure]
    first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_fsub
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (ftype : BitVec 2) (rm rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.fsub_float_aarch64_instrs_float_arithmetic_add_sub s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.fsub_float_aarch64_instrs_float_arithmetic_add_sub.mask =
      Form.fsub_float_aarch64_instrs_float_arithmetic_add_sub.value)
    (hft : fld word 22 2 = ftype) (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.fsub_float_aarch64_instrs_float_arithmetic_add_sub.seeIndex r) [.bInt .SEE]
        (arithBody bti ftype (fun fmt => fsubProg real fmt ⟨rd.toNat, rd.isLt⟩
          ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩))).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 2 < segs.length := by change 2 < 16; decide
  let arm := segs[2].get ⟨26, by change 26 < 36; decide⟩
  have hp : word &&& 0xFF20FC00#32 = 0x1E203800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 2 hseg none 244 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 1 = 1#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  rw [hroute]
  change decode_fsub_float_aarch64_instrs_float_arithmetic_add_sub (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 16 5) (fld word 22 2) _ = _
  rw [hrd, hrn, fixed12, hrm, hft]
  let t : State := { s with regs := Register.SEE.set 244 s.regs }
  change decode_fsub_float_aarch64_instrs_float_arithmetic_add_sub (real := real) rd rn 1#1 rm
    ftype t = (arithBody bti ftype (fun fmt => fsubProg real fmt ⟨rd.toNat, rd.isLt⟩
      ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 244 []
  have validRun (fmt : Format) :
      (EodCases.eodW bti (fsubProg real fmt ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
        ⟨rm.toNat, rm.isLt⟩)).run t =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => execute_aarch64_instrs_float_arithmetic_add_sub (real := real)
          rd.toNat fmt.bits rm.toNat rn.toNat true) t := by
    refine (hEod.eod_bind bti _ _ t hb cfg.aarch64 cfg.aa64el0 ?_).symm
    rw [fsubProg, calculation_run _ _ _ _ _ t cfg]
    simp only [fpSub_sail]
    exact fsub_shell real fmt ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ t cfg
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
    unfold decode_fsub_float_aarch64_instrs_float_arithmetic_add_sub
    simp (config := { decide := true }) only [Format.bits, nat, HaveFP16Ext, feature_run, hp16,
      Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure]
    first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_fmul
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (ftype : BitVec 2) (rm rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.fmul_float_aarch64_instrs_float_arithmetic_mul_product s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.fmul_float_aarch64_instrs_float_arithmetic_mul_product.mask =
      Form.fmul_float_aarch64_instrs_float_arithmetic_mul_product.value)
    (hft : fld word 22 2 = ftype) (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.fmul_float_aarch64_instrs_float_arithmetic_mul_product.seeIndex r) [.bInt .SEE]
        (arithBody bti ftype (fun fmt => fmulProg real fmt ⟨rd.toNat, rd.isLt⟩
          ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩))).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 7 < segs.length := by change 7 < 16; decide
  let arm := segs[7].get ⟨0, by change 0 < 40; decide⟩
  have hp : word &&& 0xFF20FC00#32 = 0x1E200800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 7 hseg none 410 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed15 : fld word 15 1 = 0#1 := sliceOfMask (lo := 15) (len := 1) hp (by decide)
  rw [hroute]
  change decode_fmul_float_aarch64_instrs_float_arithmetic_mul_product (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 15 1) (fld word 16 5) (fld word 22 2) _ = _
  rw [hrd, hrn, fixed15, hrm, hft]
  let t : State := { s with regs := Register.SEE.set 410 s.regs }
  change decode_fmul_float_aarch64_instrs_float_arithmetic_mul_product (real := real) rd rn 0#1 rm
    ftype t = (arithBody bti ftype (fun fmt => fmulProg real fmt ⟨rd.toNat, rd.isLt⟩
      ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 410 []
  have validRun (fmt : Format) :
      (EodCases.eodW bti (fmulProg real fmt ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
        ⟨rm.toNat, rm.isLt⟩)).run t =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => execute_aarch64_instrs_float_arithmetic_mul_product (real := real)
          rd.toNat fmt.bits rm.toNat rn.toNat false) t := by
    refine (hEod.eod_bind bti _ _ t hb cfg.aarch64 cfg.aa64el0 ?_).symm
    rw [fmulProg, calculation_run _ _ _ _ _ t cfg]
    simp only [fpMul_sail]
    exact fmul_shell real fmt ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ t cfg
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
    unfold decode_fmul_float_aarch64_instrs_float_arithmetic_mul_product
    simp (config := { decide := true }) only [Format.bits, nat, HaveFP16Ext, feature_run, hp16,
      Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure]
    first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_fdiv
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (ftype : BitVec 2) (rm rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.fdiv_float_aarch64_instrs_float_arithmetic_div s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.fdiv_float_aarch64_instrs_float_arithmetic_div.mask =
      Form.fdiv_float_aarch64_instrs_float_arithmetic_div.value)
    (hft : fld word 22 2 = ftype) (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.fdiv_float_aarch64_instrs_float_arithmetic_div.seeIndex r) [.bInt .SEE]
        (arithBody bti ftype (fun fmt => fdivProg real fmt ⟨rd.toNat, rd.isLt⟩
          ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩))).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 5 < segs.length := by change 5 < 16; decide
  let arm := segs[5].get ⟨6, by change 6 < 37; decide⟩
  have hp : word &&& 0xFF20FC00#32 = 0x1E201800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 5 hseg none 344 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  change decode_fdiv_float_aarch64_instrs_float_arithmetic_div (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 22 2) _ = _
  rw [hrd, hrn, hrm, hft]
  let t : State := { s with regs := Register.SEE.set 344 s.regs }
  change decode_fdiv_float_aarch64_instrs_float_arithmetic_div (real := real) rd rn rm
    ftype t = (arithBody bti ftype (fun fmt => fdivProg real fmt ⟨rd.toNat, rd.isLt⟩
      ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 344 []
  have validRun (fmt : Format) :
      (EodCases.eodW bti (fdivProg real fmt ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
        ⟨rm.toNat, rm.isLt⟩)).run t =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => execute_aarch64_instrs_float_arithmetic_div (real := real)
          rd.toNat fmt.bits rm.toNat rn.toNat) t := by
    refine (hEod.eod_bind bti _ _ t hb cfg.aarch64 cfg.aa64el0 ?_).symm
    rw [fdivProg, calculation_run _ _ _ _ _ t cfg]
    simp only [fpDiv_sail]
    exact fdiv_shell real fmt ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ t cfg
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
    unfold decode_fdiv_float_aarch64_instrs_float_arithmetic_div
    simp (config := { decide := true }) only [Format.bits, nat, HaveFP16Ext, feature_run, hp16,
      Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure]
    first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_fmadd
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (ftype : BitVec 2) (rm ra rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.fmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.fmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub.mask =
      Form.fmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub.value)
    (hft : fld word 22 2 = ftype) (hrm : fld word 16 5 = rm)
    (hra : fld word 10 5 = ra) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.fmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub.seeIndex r) [.bInt .SEE]
        (arithBody bti ftype (fun fmt => fmaddProg real fmt ⟨rd.toNat, rd.isLt⟩
          ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ ⟨ra.toNat, ra.isLt⟩))).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 5 < segs.length := by change 5 < 16; decide
  let arm := segs[5].get ⟨7, by change 7 < 37; decide⟩
  have hp : word &&& 0xFF208000#32 = 0x1F000000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 5 hseg none 345 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed15 : fld word 15 1 = 0#1 := sliceOfMask (lo := 15) (len := 1) hp (by decide)
  have fixed21 : fld word 21 1 = 0#1 := sliceOfMask (lo := 21) (len := 1) hp (by decide)
  rw [hroute]
  change decode_fmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 10 5) (fld word 15 1) (fld word 16 5)
    (fld word 21 1) (fld word 22 2) _ = _
  rw [hrd, hrn, hra, fixed15, hrm, fixed21, hft]
  let t : State := { s with regs := Register.SEE.set 345 s.regs }
  change decode_fmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub (real := real) rd rn ra
    0#1 rm 0#1 ftype t = (arithBody bti ftype (fun fmt => fmaddProg real fmt ⟨rd.toNat, rd.isLt⟩
      ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ ⟨ra.toNat, ra.isLt⟩)).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 345 []
  have validRun (fmt : Format) :
      (EodCases.eodW bti (fmaddProg real fmt ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
        ⟨rm.toNat, rm.isLt⟩ ⟨ra.toNat, ra.isLt⟩)).run t =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => execute_aarch64_instrs_float_arithmetic_mul_add_sub (real := real)
          ra.toNat rd.toNat fmt.bits rm.toNat rn.toNat false false) t := by
    refine (hEod.eod_bind bti _ _ t hb cfg.aarch64 cfg.aa64el0 ?_).symm
    rw [fmaddProg, calculation_run _ _ _ _ _ t cfg]
    simp only [fpMulAdd_sail]
    exact fmadd_shell real fmt ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩
      ⟨ra.toNat, ra.isLt⟩ t cfg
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
    unfold decode_fmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub
    simp (config := { decide := true }) only [Format.bits, nat, HaveFP16Ext, feature_run, hp16,
      Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure]
    first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

end IsaWitness.ModelIface.Decode.FormsStep.ScalarFpArith
