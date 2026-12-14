/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.FpUnpack

/-!
# `FormsStep` for `ScalarFP` sign forms: `FABS`, `FNEG` (D963)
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
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.ModelIface.Decode.FormsStep.ScalarFpSign

def bits (neg : Bool) (fmt : Format) (op : BitVec fmt.bits) : BitVec fmt.bits :=
  if neg then
    Sail.BitVec.castWidth ((Complement.complement
      (BitVec.setWidth 1 (BitVec.join1 [(BitVec.access op
        (Sail.Int.toNatChecked ((Sail.BitVec.length op) -i 1)))]))) +++
      Sail.BitVec.extractLsb op (Sail.Int.toNatChecked ((Sail.BitVec.length op) -i 2)) 0)
  else
    Sail.BitVec.castWidth (0#1 +++
      Sail.BitVec.extractLsb op (Sail.Int.toNatChecked ((Sail.BitVec.length op) -i 2)) 0)

def isNaN (kind : FPType) : Bool :=
  (kind == .FPType_SNaN) || (kind == .FPType_QNaN)

def site (neg : Bool) : Nat := if neg then 1081 else 918

def value (real : Type) [SailReal real] (neg : Bool) (fmt : Format)
    (op : BitVec fmt.bits) (fpcr : BitVec 64) : Effects (BitVec fmt.bits) :=
  .bump (site neg) (do
    let alt ← Effects.alternateFP
    if alt && (_get_FPCRType_AH fpcr == 1#1) then
      let (kind, _, _) ← unpackWithExceptions (real := real) fmt op fpcr false
      pure (if isNaN kind then op else bits neg fmt op)
    else pure (bits neg fmt op))

def opcode (neg : Bool) : FPUnaryOp :=
  if neg then .FPUnaryOp_NEG else .FPUnaryOp_ABS

def program (real : Type) [SailReal real] (neg : Bool) (fmt : Format) (d n : Fin 32) : Prog :=
  calculation fmt d d (SimdReg.readV n fmt.bits) (value real neg fmt)

private theorem value_sail
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    (real : Type) [SailReal real] (neg : Bool) (fmt : Format)
    (op : BitVec fmt.bits) (fpcr : BitVec 64) :
    (value real neg fmt op fpcr).sail = (do
      let _ ← occLabel (site neg)
      let alt ← Effects.alternateModel
      if alt && (_get_FPCRType_AH fpcr == 1#1) then
        let (kind, _, _) ← FPUnpack__1 (real := real) op fpcr false
        pure (if isNaN kind then op else bits neg fmt op)
      else pure (bits neg fmt op) : SailM (BitVec fmt.bits)) := by
  unfold value
  rw [Effects.sail]
  simp only [Effects.sail_bind_effect, Effects.sail_alternateFP, Effects.sail_if,
    Effects.sail_pure, unpackWithExceptions_sail]
  rfl

private theorem runLift {R A : Type} (m : SailM A) :
    ExceptT.run (liftM m : SailME R A) =
      (Except.ok <$> m : SailM (Except (Sail.Error exception ⊕ R) A)) := rfl

private theorem runIf {R A : Type} (p : Prop) [Decidable p] (yes no : SailME R A) :
    ExceptT.run (if p then yes else no) =
      (if p then ExceptT.run yes else ExceptT.run no) := by
  split <;> rfl

private theorem runExit {R A : Type} (v : R) :
    ExceptT.run (SailME.throw v : SailME R A) = pure (.error (.inr v)) := rfl

theorem value_run
    [hEod : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    (real : Type) [SailReal real] (neg : Bool) (fmt : Format) (op : BitVec fmt.bits)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (value real neg fmt op (fpcrAt s.regs)).sail s =
      (if neg then FPNeg (real := real) op else FPAbs (real := real) op) s := by
  have length : ((Sail.BitVec.length op == 16) ||
      ((Sail.BitVec.length op == 32) || (Sail.BitVec.length op == 64))) = true := by
    cases fmt <;> rfl
  have alt (k : Nat) := Effects.alternateModel_run (bumpState k s) cfg
  have aa (k : Nat) := hEod.usingAArch32_run (bumpState k s) cfg.aarch64 cfg.aa64el0
  have same (k : Nat) : (bumpState k s).regs = s.regs := rfl
  rw [value_sail]
  cases neg <;>
    simp only [site, Bool.false_eq_true, ↓reduceIte, FPAbs, FPNeg, SailME.run,
      PreSail.PreSailME.run,
      liftM_bind, liftM_pure, liftM_map, map_eq_pure_bind, bind_assoc, pure_bind, bind_pure,
      ExceptT.run_bind, ExceptT.run_pure, runLift, runIf, runExit]
  all_goals
    cases afp : featureAt s.regs .FEAT_AFP <;>
    cases ah : _get_FPCRType_AH (fpcrAt s.regs) == 1#1 <;>
      simp only [Bind.bind, EStateM.bind, occLabel_run, undefined_FPType, PreSail.internal_pick_at,
        PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, Pure.pure, EStateM.pure,
        ArmFull.assert, PreSail.assert, length, Functor.map, EStateM.map, aa, Bool.not_false,
        HaveAltFP, feature_run, fpcr_read_run, alt, same, bits, isNaN, afp, ah,
        Bool.false_and, Bool.true_and, Bool.true_eq, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rfl |
      split
      · rename_i v t h
        by_cases nan : (v.1 == .FPType_SNaN || v.1 == .FPType_QNaN) = true <;>
          simp only [nan, Bool.false_eq_true, ↓reduceIte, EStateM.pure]
      · rfl

theorem program_run
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hEod : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
    [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
    [hVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
    (real : Type) [SailReal real] (neg : Bool) (fmt : Format) (d n : Fin 32)
    (s : State) (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    execute_aarch64_instrs_float_arithmetic_unary (real := real) d.val fmt.bits (opcode neg) n.val s
      = (program real neg fmt d n).run s := by
  rw [program, calculation_run _ _ _ _ _ s ready]
  unfold execute_aarch64_instrs_float_arithmetic_unary calculationModel CheckFPEnabled64
  cases check : AArch64_CheckFPEnabled () s with
  | error e t => simp only [Bind.bind, EStateM.bind, check]
  | ok checked t =>
    cases checked
    have same := hSA.checkFPEnabled_regs s t ready.el0 ready.noAArch32Above ready.aa64el0 check
    have cfg : ReadyBtiStep.ExecutionConfig t.regs := by rwa [same]
    have absNoMove : bne FPUnaryOp.FPUnaryOp_ABS .FPUnaryOp_MOV = true := rfl
    have negNoMove : bne FPUnaryOp.FPUnaryOp_NEG .FPUnaryOp_MOV = true := rfl
    have zeroSeed : (integer_subrange 0 127 0 : BitVec 128) = BitVec.zero 128 := rfl
    let plan := mergePlan (fpcrAt t.regs) t.regs
    let mid := BtiStep.bumpsState plan.2 t
    have midSame : mid.regs = t.regs := bumpsState_regs _ _
    have midCfg : ReadyBtiStep.ExecutionConfig mid.regs := by rwa [midSame]
    have merged : IsMerging (fpcrAt t.regs) t = .ok plan.1 mid := merging_run _ t cfg
    have destRead := readV_run d 128 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) mid
    have srcRead := readV_run n fmt.bits fmt.legal mid
    have valueEq : (value real neg fmt (SimdReg.readV n fmt.bits t.regs) (fpcrAt t.regs)).sail mid =
        (if neg then FPNeg (real := real) (SimdReg.readV n fmt.bits t.regs)
          else FPAbs (real := real) (SimdReg.readV n fmt.bits t.regs)) mid := by
      simpa only [midSame] using
        value_run real neg fmt (SimdReg.readV n fmt.bits t.regs) mid midCfg
    cases neg <;> simp only [opcode, Bool.false_eq_true, ↓reduceIte, absNoMove, negNoMove,
      map_eq_pure_bind, bind_assoc, pure_bind, bind_pure]
    all_goals cases choice : plan.1 <;>
      simp only [accumulateModel, Bind.bind, EStateM.bind, check, merged, choice, destRead,
        srcRead, fpcr_read_run, midSame, valueEq, Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
        zeroSeed, Pure.pure, EStateM.pure, Zeros, get, getThe, MonadStateOf.get, EStateM.get,
        Sail.BitVec.castWidth_eq]

def signBody (real : Type) [SailReal real] (neg bti : Bool) (bump : Nat)
    (ftype : BitVec 2) (rn rd : BitVec 5) : Prog :=
  let valid (fmt : Format) : Prog :=
    BtiStep.bumps [bump] (EodCases.eodW bti
      (program real neg fmt ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩))
  match Format.select ftype with
  | none => eodInvalid bti
  | some .half => testRegs (fun r => featureAt r .FEAT_FP16) (valid .half) (eodInvalid bti)
  | some .single => valid .single
  | some .double => valid .double

theorem step_fabs
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
    [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
    [hVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (ftype : BitVec 2) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.fabs_float_aarch64_instrs_float_arithmetic_unary s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.fabs_float_aarch64_instrs_float_arithmetic_unary.mask =
      Form.fabs_float_aarch64_instrs_float_arithmetic_unary.value)
    (hft : fld word 22 2 = ftype) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.fabs_float_aarch64_instrs_float_arithmetic_unary.seeIndex r) [.bInt .SEE]
        (signBody real false bti 4107 ftype rn rd)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 1 < segs.length := by change 1 < 16; decide
  let arm := segs[1].get ⟨34, by change 34 < 41; decide⟩
  have hp : word &&& 0xFF3FFC00#32 = 0x1E20C000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 1 hseg none 211 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed15 : fld word 15 2 = 1#2 := sliceOfMask (lo := 15) (len := 2) hp (by decide)
  rw [hroute]
  change decode_fabs_float_aarch64_instrs_float_arithmetic_unary (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 15 2) (fld word 22 2) _ = _
  rw [hrd, hrn, fixed15, hft]
  let t : State := { s with regs := Register.SEE.set 211 s.regs }
  change decode_fabs_float_aarch64_instrs_float_arithmetic_unary (real := real) rd rn 1#2 ftype t =
    (signBody real false bti 4107 ftype rn rd).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 211 []
  have validRun (fmt : Format) :
      (BtiStep.bumps [4107] (EodCases.eodW bti
        (program real false fmt ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩))).run t =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => execute_aarch64_instrs_float_arithmetic_unary (real := real)
          rd.toNat fmt.bits .FPUnaryOp_ABS rn.toNat) (BtiStep.bumpsState [4107] t) := by
    rw [bumps_run]
    let u := BtiStep.bumpsState [4107] t
    have hu : u.regs = t.regs := bumpsState_regs _ _
    have cu : ReadyBtiStep.ExecutionConfig u.regs := by rwa [hu]
    exact (hEod.eod_bind bti _ _ u (by rwa [hu]) cu.aarch64 cu.aa64el0
      (program_run real false fmt ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ u cu)).symm
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [signBody, Format.select, testRegs_run,
        hp16, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [validRun] | rw [invRun]
  all_goals
    unfold decode_fabs_float_aarch64_instrs_float_arithmetic_unary
    simp (config := { decide := true }) only [Format.bits, nat, HaveFP16Ext, feature_run, hp16,
      Bool.false_eq_true, ↓reduceIte, BtiStep.bumpsState, List.foldl, bumpState, bind,
      EStateM.bind, PreSail.occLabel, undefined_FPUnaryOp, PreSail.internal_pick_at,
      modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure, get,
      getThe, MonadStateOf.get, EStateM.get]
    first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_fneg
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
    [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
    [hVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (ftype : BitVec 2) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.fneg_float_aarch64_instrs_float_arithmetic_unary s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.fneg_float_aarch64_instrs_float_arithmetic_unary.mask =
      Form.fneg_float_aarch64_instrs_float_arithmetic_unary.value)
    (hft : fld word 22 2 = ftype) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.fneg_float_aarch64_instrs_float_arithmetic_unary.seeIndex r) [.bInt .SEE]
        (signBody real true bti 4109 ftype rn rd)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 1 < segs.length := by change 1 < 16; decide
  let arm := segs[1].get ⟨36, by change 36 < 41; decide⟩
  have hp : word &&& 0xFF3FFC00#32 = 0x1E214000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 1 hseg none 213 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed15 : fld word 15 2 = 2#2 := sliceOfMask (lo := 15) (len := 2) hp (by decide)
  rw [hroute]
  change decode_fneg_float_aarch64_instrs_float_arithmetic_unary (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 15 2) (fld word 22 2) _ = _
  rw [hrd, hrn, fixed15, hft]
  let t : State := { s with regs := Register.SEE.set 213 s.regs }
  change decode_fneg_float_aarch64_instrs_float_arithmetic_unary (real := real) rd rn 2#2 ftype t =
    (signBody real true bti 4109 ftype rn rd).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 213 []
  have validRun (fmt : Format) :
      (BtiStep.bumps [4109] (EodCases.eodW bti
        (program real true fmt ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩))).run t =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => execute_aarch64_instrs_float_arithmetic_unary (real := real)
          rd.toNat fmt.bits .FPUnaryOp_NEG rn.toNat) (BtiStep.bumpsState [4109] t) := by
    rw [bumps_run]
    let u := BtiStep.bumpsState [4109] t
    have hu : u.regs = t.regs := bumpsState_regs _ _
    have cu : ReadyBtiStep.ExecutionConfig u.regs := by rwa [hu]
    exact (hEod.eod_bind bti _ _ u (by rwa [hu]) cu.aarch64 cu.aa64el0
      (program_run real true fmt ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ u cu)).symm
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [signBody, Format.select, testRegs_run,
        hp16, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [validRun] | rw [invRun]
  all_goals
    unfold decode_fneg_float_aarch64_instrs_float_arithmetic_unary
    simp (config := { decide := true }) only [Format.bits, nat, HaveFP16Ext, feature_run, hp16,
      Bool.false_eq_true, ↓reduceIte, BtiStep.bumpsState, List.foldl, bumpState, bind,
      EStateM.bind, PreSail.occLabel, undefined_FPUnaryOp, PreSail.internal_pick_at,
      modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure, get,
      getThe, MonadStateOf.get, EStateM.get]
    first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

end IsaWitness.ModelIface.Decode.FormsStep.ScalarFpSign
