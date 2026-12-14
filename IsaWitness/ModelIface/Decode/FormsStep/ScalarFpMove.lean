/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.FpKit

/-!
# `FormsStep` for `ScalarFP` move/select forms: `FCSEL`, `FMOV (imm)`, `FMOV (reg)` (D963)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.FpKit
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.ModelIface.Decode.FormsStep.ScalarFpMove

inductive MoveSource where
  | select (cond : BitVec 4) (n m : Fin 32)
  | immediate (imm : BitVec 8)

def moveSites : MoveSource → List Nat
  | .select _ _ _ => [669]
  | .immediate _ => []

def expandImm (fmt : Format) (imm : BitVec 8) : BitVec fmt.bits :=
  let sign := BitVec.setWidth 1 (BitVec.join1 [BitVec.access imm 7])
  let topExp := BitVec.setWidth 1 (BitVec.join1 [BitVec.access imm 6])
  let expTail := Sail.BitVec.extractLsb imm 5 4
  let fracTop := Sail.BitVec.extractLsb imm 3 0
  match fmt with
  | .half =>
    sign +++ ((~~~topExp +++ BitVec.replicateBits topExp 2) +++ expTail) +++ (fracTop +++ 0#6)
  | .single =>
    sign +++ ((~~~topExp +++ BitVec.replicateBits topExp 5) +++ expTail) +++ (fracTop +++ 0#19)
  | .double =>
    sign +++ ((~~~topExp +++ BitVec.replicateBits topExp 8) +++ expTail) +++ (fracTop +++ 0#48)

theorem expandImm_run (fmt : Format) (imm : BitVec 8) (s : State) :
    VFPExpandImm imm fmt.bits s = .ok (expandImm fmt imm) s := by
  cases fmt <;> rfl

def moveValue (fmt : Format) (src : MoveSource) (r : Regs) : BitVec fmt.bits :=
  match src with
  | .select cond n m =>
    if condHolds cond r.PSTATE then SimdReg.readV n fmt.bits r else SimdReg.readV m fmt.bits r
  | .immediate imm => expandImm fmt imm

def moveProg (fmt : Format) (d : Fin 32) (src : MoveSource) : Prog :=
  checkFpen (BtiStep.bumps (moveSites src) (SimdReg.writeV d (moveValue fmt src)))

private def moveExec (fmt : Format) (d : Fin 32) (src : MoveSource) : SailM Unit :=
  match src with
  | .select cond n m =>
    execute_aarch64_instrs_float_move_fp_select cond d.val fmt.bits m.val n.val
  | .immediate imm =>
    execute_aarch64_instrs_float_move_fp_imm d.val fmt.bits (expandImm fmt imm)

private theorem moveExec_run
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
    (fmt : Format) (d : Fin 32) (src : MoveSource) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    moveExec fmt d src s = (moveProg fmt d src).run s := by
  rw [moveProg, ← hSA.checkFpen_run _ s cfg.el0 cfg.noAArch32Above cfg.aa64el0]
  cases h : AArch64_CheckFPEnabled () s with
  | error e t =>
    cases src <;>
      simp only [moveExec, execute_aarch64_instrs_float_move_fp_select,
        execute_aarch64_instrs_float_move_fp_imm, CheckFPEnabled64, Bind.bind, EStateM.bind, h]
  | ok checked t =>
    cases checked
    have same := hSA.checkFPEnabled_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 h
    have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [same]
    cases src with
    | immediate imm =>
      simp only [moveExec, execute_aarch64_instrs_float_move_fp_imm, CheckFPEnabled64, Bind.bind,
        EStateM.bind, h, moveSites, bumps_run, BtiStep.bumpsState, List.foldl,
        Sail.BitVec.castWidth_eq]
      exact hVS.writeV_run d fmt.legal (moveValue fmt (.immediate imm)) t cfgT
    | select cond n m =>
      let out := bumpState 669 t
      have cfgOut : ReadyBtiStep.ExecutionConfig out.regs := cfgT
      have c := condition_run cond t
      have stable : out.regs = t.regs := rfl
      simp only [moveExec, execute_aarch64_instrs_float_move_fp_select, CheckFPEnabled64,
        map_eq_pure_bind, bind_assoc, pure_bind, bind_pure, Sail.BitVec.castWidth_eq,
        Bind.bind, EStateM.bind, h, moveSites, bumps_run, BtiStep.bumpsState, List.foldl, c]
      change _ = (SimdReg.writeV d (moveValue fmt (.select cond n m))).run out
      rw [← hVS.writeV_run d fmt.legal (moveValue fmt (.select cond n m)) out cfgOut]
      have nRead := readV_run n fmt.bits fmt.legal (bumpState 669 t)
      have mRead := readV_run m fmt.bits fmt.legal (bumpState 669 t)
      cases take : condHolds cond t.regs.PSTATE <;>
        simp only [moveValue, stable, take, Bool.false_eq_true, ↓reduceIte, nRead, mRead, Bind.bind,
          EStateM.bind, Pure.pure, EStateM.pure] <;> rfl

def fcselBody (bti : Bool) (ftype : BitVec 2) (rm : BitVec 5) (cond : BitVec 4)
    (rn rd : BitVec 5) : Prog :=
  let d : Fin 32 := ⟨rd.toNat, rd.isLt⟩
  let src := MoveSource.select cond ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩
  match Format.select ftype with
  | none => eodInvalid bti
  | some .half =>
    testRegs (fun r => featureAt r .FEAT_FP16)
      (EodCases.eodW bti (moveProg .half d src)) (eodInvalid bti)
  | some .single => EodCases.eodW bti (moveProg .single d src)
  | some .double => EodCases.eodW bti (moveProg .double d src)

theorem step_fcsel
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
    {real : Type} [Sail.SailReal real]
    (ftype : BitVec 2) (rm : BitVec 5) (cond : BitVec 4) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.fcsel_float_aarch64_instrs_float_move_fp_select s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.fcsel_float_aarch64_instrs_float_move_fp_select.mask =
      Form.fcsel_float_aarch64_instrs_float_move_fp_select.value)
    (hft : fld word 22 2 = ftype) (hrm : fld word 16 5 = rm) (hc : fld word 12 4 = cond)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.fcsel_float_aarch64_instrs_float_move_fp_select.seeIndex r) [.bInt .SEE]
        (fcselBody bti ftype rm cond rn rd)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 3 < segs.length := by change 3 < 16; decide
  let arm := segs[3].get ⟨20, by change 20 < 43; decide⟩
  have hp : word &&& 0xFF200C00#32 = 0x1E200C00#32 := pinned
  have hroute := decodeCertified (real := real) pc s 3 hseg none 274 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  change decode_fcsel_float_aarch64_instrs_float_move_fp_select
    (fld word 0 5) (fld word 5 5) (fld word 12 4) (fld word 16 5) (fld word 22 2) _ = _
  rw [hrd, hrn, hc, hrm, hft]
  let t : State := { s with regs := Register.SEE.set 274 s.regs }
  change decode_fcsel_float_aarch64_instrs_float_move_fp_select rd rn cond rm ftype t =
    (fcselBody bti ftype rm cond rn rd).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 274 []
  have validRun (fmt : Format) :
      (EodCases.eodW bti (moveProg fmt ⟨rd.toNat, rd.isLt⟩
        (.select cond ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩))).run t =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => moveExec fmt ⟨rd.toNat, rd.isLt⟩
          (.select cond ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)) t :=
    (hEod.eod_bind bti _ _ t hb cfg.aarch64 cfg.aa64el0
      (moveExec_run fmt _ _ t cfg)).symm
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [fcselBody, Format.select, testRegs, Prog.run,
        bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
        hp16, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [validRun] | rw [invRun]
  all_goals
    unfold decode_fcsel_float_aarch64_instrs_float_move_fp_select
    simp (config := { decide := true }) only [moveExec, HaveFP16Ext, feature_run, hp16,
      Bool.false_eq_true, ↓reduceIte, nat, bind, EStateM.bind, pure, EStateM.pure,
      Functor.map, EStateM.map, Sail.BitVec.castWidth_eq, Format.bits]
    first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

def fmovImmBody (bti : Bool) (ftype : BitVec 2) (imm : BitVec 8) (rd : BitVec 5) : Prog :=
  let d : Fin 32 := ⟨rd.toNat, rd.isLt⟩
  let src := MoveSource.immediate imm
  match Format.select ftype with
  | none => eodInvalid bti
  | some .half =>
    testRegs (fun r => featureAt r .FEAT_FP16)
      (EodCases.eodW bti (moveProg .half d src)) (eodInvalid bti)
  | some .single => EodCases.eodW bti (moveProg .single d src)
  | some .double => EodCases.eodW bti (moveProg .double d src)

theorem step_fmovImm
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
    {real : Type} [Sail.SailReal real]
    (ftype : BitVec 2) (imm : BitVec 8) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.fmov_float_imm_aarch64_instrs_float_move_fp_imm s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.fmov_float_imm_aarch64_instrs_float_move_fp_imm.mask =
      Form.fmov_float_imm_aarch64_instrs_float_move_fp_imm.value)
    (hft : fld word 22 2 = ftype) (himm : fld word 13 8 = imm) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.fmov_float_imm_aarch64_instrs_float_move_fp_imm.seeIndex r) [.bInt .SEE]
        (fmovImmBody bti ftype imm rd)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 6 < segs.length := by change 6 < 16; decide
  let arm := segs[6].get ⟨32, by change 32 < 35; decide⟩
  have hp : word &&& 0xFF201FE0#32 = 0x1E201000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 6 hseg none 407 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  change decode_fmov_float_imm_aarch64_instrs_float_move_fp_imm
    (fld word 0 5) (fld word 13 8) (fld word 22 2) _ = _
  rw [hrd, himm, hft]
  let t : State := { s with regs := Register.SEE.set 407 s.regs }
  change decode_fmov_float_imm_aarch64_instrs_float_move_fp_imm rd imm ftype t =
    (fmovImmBody bti ftype imm rd).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 407 []
  have validRun (fmt : Format) :
      (EodCases.eodW bti (moveProg fmt ⟨rd.toNat, rd.isLt⟩ (.immediate imm))).run t =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => moveExec fmt ⟨rd.toNat, rd.isLt⟩ (.immediate imm)) t :=
    (hEod.eod_bind bti _ _ t hb cfg.aarch64 cfg.aa64el0
      (moveExec_run fmt _ _ t cfg)).symm
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [fmovImmBody, Format.select, testRegs, Prog.run,
        bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
        hp16, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [validRun] | rw [invRun]
  all_goals
    unfold decode_fmov_float_imm_aarch64_instrs_float_move_fp_imm
    simp (config := { decide := true }) only [moveExec, HaveFP16Ext, feature_run, hp16,
      Bool.false_eq_true, ↓reduceIte, nat, bind, EStateM.bind, pure, EStateM.pure,
      Functor.map, EStateM.map, Sail.BitVec.castWidth_eq, expandImm_run .half,
      expandImm_run .single, expandImm_run .double, Format.bits]
    first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

def fmovRegProg (fmt : Format) (d n : Fin 32) : Prog :=
  checkFpen (.peek (SimdReg.readV n fmt.bits) (finish fmt d 0))

private theorem fmovReg_run
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
    (real : Type) [Sail.SailReal real] (fmt : Format) (d n : Fin 32) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    execute_aarch64_instrs_float_arithmetic_unary (real := real) d.val fmt.bits .FPUnaryOp_MOV
      n.val s = (fmovRegProg fmt d n).run s := by
  rw [fmovRegProg, ← hSA.checkFpen_run _ s ready.el0 ready.noAArch32Above ready.aa64el0]
  unfold execute_aarch64_instrs_float_arithmetic_unary CheckFPEnabled64
  cases h : AArch64_CheckFPEnabled () s with
  | error e t => simp only [Bind.bind, EStateM.bind, h]
  | ok a t =>
    cases a
    simp only [map_eq_pure_bind, bind_assoc, pure_bind, bind_pure]
    have same := hSA.checkFPEnabled_regs s t ready.el0 ready.noAArch32Above ready.aa64el0 h
    have cfg : ReadyBtiStep.ExecutionConfig t.regs := by rwa [same]
    have r := readV_run n fmt.bits fmt.legal t
    have seed : (integer_subrange 0 127 0 : BitVec 128) = 0 := by decide
    have noMerge : bne FPUnaryOp.FPUnaryOp_MOV FPUnaryOp.FPUnaryOp_MOV = false := rfl
    simp only [Bind.bind, EStateM.bind, h, r, fpcr_read_run, Prog.run, noMerge,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure, Functor.map, EStateM.map,
      Sail.BitVec.castWidth_eq, seed]
    exact (finish_run fmt d 0 (SimdReg.readV n fmt.bits t.regs) t cfg).symm

def fmovBody (bti : Bool) (ftype : BitVec 2) (rn rd : BitVec 5) : Prog :=
  let d : Fin 32 := ⟨rd.toNat, rd.isLt⟩
  let n : Fin 32 := ⟨rn.toNat, rn.isLt⟩
  let mk (fmt : Format) := BtiStep.bumps [4108] (EodCases.eodW bti (fmovRegProg fmt d n))
  match Format.select ftype with
  | none => eodInvalid bti
  | some .half => testRegs (fun r => featureAt r .FEAT_FP16) (mk .half) (eodInvalid bti)
  | some .single => mk .single
  | some .double => mk .double

theorem step_fmov
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
    {real : Type} [Sail.SailReal real]
    (ftype : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.fmov_float_aarch64_instrs_float_arithmetic_unary s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.fmov_float_aarch64_instrs_float_arithmetic_unary.mask =
      Form.fmov_float_aarch64_instrs_float_arithmetic_unary.value)
    (hft : fld word 22 2 = ftype) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.fmov_float_aarch64_instrs_float_arithmetic_unary.seeIndex r) [.bInt .SEE]
        (fmovBody bti ftype rn rd)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 1 < segs.length := by change 1 < 16; decide
  let arm := segs[1].get ⟨35, by change 35 < 41; decide⟩
  have hp : word &&& 0xFF3FFC00#32 = 0x1E204000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 1 hseg none 212 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed15 : fld word 15 2 = 0#2 := sliceOfMask (lo := 15) (len := 2) hp (by decide)
  rw [hroute]
  change decode_fmov_float_aarch64_instrs_float_arithmetic_unary (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 15 2) (fld word 22 2) _ = _
  rw [hrd, hrn, fixed15, hft]
  let t : State := { s with regs := Register.SEE.set 212 s.regs }
  change decode_fmov_float_aarch64_instrs_float_arithmetic_unary (real := real) rd rn 0#2 ftype t =
    (fmovBody bti ftype rn rd).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 212 []
  have validRun (fmt : Format) :
      (BtiStep.bumps [4108] (EodCases.eodW bti
        (fmovRegProg fmt ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩))).run t =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => execute_aarch64_instrs_float_arithmetic_unary (real := real)
          rd.toNat fmt.bits .FPUnaryOp_MOV rn.toNat) (BtiStep.bumpsState [4108] t) := by
    rw [bumps_run]
    let u := BtiStep.bumpsState [4108] t
    have hu : u.regs = t.regs := bumpsState_regs _ _
    have cu : ReadyBtiStep.ExecutionConfig u.regs := by rwa [hu]
    exact (hEod.eod_bind bti _ _ u (by rwa [hu]) cu.aarch64 cu.aa64el0
      (fmovReg_run real fmt ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ u cu)).symm
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [fmovBody, Format.select, testRegs, Prog.run, bind,
        EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
        hp16, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [validRun] | rw [invRun]
  all_goals
    unfold decode_fmov_float_aarch64_instrs_float_arithmetic_unary
    simp (config := { decide := true }) only [Format.bits, nat, HaveFP16Ext, feature_run, hp16,
      Bool.false_eq_true, ↓reduceIte, BtiStep.bumpsState, List.foldl, bumpState, bind,
      EStateM.bind, PreSail.occLabel, undefined_FPUnaryOp, PreSail.internal_pick_at,
      modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure, get,
      getThe, MonadStateOf.get, EStateM.get]
    first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

end IsaWitness.ModelIface.Decode.FormsStep.ScalarFpMove
