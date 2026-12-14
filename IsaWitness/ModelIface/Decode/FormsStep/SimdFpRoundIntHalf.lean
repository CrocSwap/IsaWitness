/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdFpRoundIntN

/-!
# `FormsStep` for SIMD FP16 `FRINT*` (7 forms, D963)
-/

@[expose] public noncomputable section
open Sail Sail.SailReal Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.SimdReg IsaWitness.Std.VectorLanes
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
open IsaWitness.ModelIface.Decode.FormsStep.FpRoundIntegralValue
open IsaWitness.ModelIface.Decode.FormsStep.SimdFpRoundIntN
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.SimdFpRoundIntHalf
variable [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
variable [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
variable [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
variable [hVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
variable [hRT : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.RangeTransfer.Facts]

inductive SLayout : Format → Nat → Type
  | halves (wide : Bool) : SLayout .half (dataSize wide)
  | singles (wide : Bool) : SLayout .single (dataSize wide)
  | doubles : SLayout .double 128

def SLayout.lanes {fmt : Format} {w : Nat} : SLayout fmt w → Nat
  | .halves wide => if wide then 8 else 4
  | .singles wide => if wide then 4 else 2
  | .doubles => 2

theorem SLayout.covers {fmt : Format} {w : Nat} (g : SLayout fmt w) :
    g.lanes * fmt.bits = w := by
  cases g <;> (try cases ‹Bool›) <;> rfl

theorem SLayout.legal {fmt : Format} {w : Nat} (g : SLayout fmt w) : SimdReg.Width w := by
  cases g
  · exact dataSize_legal _
  · exact dataSize_legal _
  · exact dataSize_legal true

private theorem laneBound {fmt : Format} {w : Nat} (g : SLayout fmt w)
    (i : Nat) (inside : i < g.lanes) : (i + 1) * fmt.bits ≤ w := by
  rw [← g.covers]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt inside)

private abbrev SCarry (fmt : Format) (w : Nat) := BitVec fmt.bits × BitVec w

private def sLaneModel {real : Type} [SailReal real] {fmt : Format} {w : Nat}
    (precise : Bool) (mode : FpRounding) (input : BitVec w) (i : Int) (prior : SCarry fmt w) :
    SailM (SCarry fmt w) := do
  let op ← Elem_read input i fmt.bits
  let fpcr ← FPCR_read ()
  let value ← FPRoundInt (real := real) op fpcr mode.model precise
  let result ← Elem_set prior.2 i fmt.bits value
  pure (op, result)

def sLaneProgram {real : Type} [SailReal real] [SailReal.Laws real] {fmt : Format} {w : Nat}
    (precise : Bool) (mode : FpRounding) (input : BitVec w) (i : Nat)
    (prior : BitVec w) (next : BitVec w → Prog) : Prog :=
  .peek fpcrAt (fun fpcr =>
    (RI.compute (real := real) fmt mode precise (element input i fmt.bits) fpcr).lower
      (fun value => next (insert prior i fmt.bits value)))

private theorem sLane_run {real : Type} [SailReal real] [SailReal.Laws real]
    {fmt : Format} {w : Nat} (g : SLayout fmt w)
    (precise : Bool) (mode : FpRounding) (input : BitVec w) (i : Nat) (inside : i < g.lanes)
    (prior : SCarry fmt w) (m : SCarry fmt w → SailM Unit) (k : BitVec w → Prog) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (next : ∀ v t, ReadyBtiStep.ExecutionConfig t.regs → m v t = (k v.2).run t) :
    EStateM.bind (sLaneModel (real := real) precise mode input i prior) m s =
      (sLaneProgram (real := real) (fmt := fmt) precise mode input i prior.2 k).run s := by
  simp only [sLaneProgram, Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
  let op := element input i fmt.bits
  let arithmetic := RI.compute (real := real) fmt mode precise op (fpcrAt s.regs)
  change _ = (arithmetic.lower (fun v => k (insert prior.2 i fmt.bits v))).run s
  rw [Effects.lower_run _ _ _ cfg]
  have same := RI.compute_sail (real := real) fmt mode precise op (fpcrAt s.regs)
  change arithmetic.sail = FPRoundInt (real := real) op (fpcrAt s.regs) mode.model precise at same
  rw [same]
  have read := element_run input i fmt.bits (laneBound g i inside) s
  simp only [sLaneModel, Bind.bind, EStateM.bind, read, fpcr_read_run,
    show element input i fmt.bits = op from rfl]
  cases h : FPRoundInt (real := real) op (fpcrAt s.regs) mode.model precise s with
  | error e t => simp only [h, EStateM.bind]
  | ok v t =>
    have ready := Effects.ready_of_sail_ok arithmetic s cfg v t (by rw [same]; exact h)
    have placed := insert_run prior.2 i fmt.bits v (laneBound g i inside) t
    simp only [h, EStateM.bind, placed, Pure.pure, EStateM.pure]
    exact next (op, insert prior.2 i fmt.bits v) t ready

def sLoopProgram {real : Type} [SailReal real] [SailReal.Laws real] {fmt : Format} {w : Nat}
    (g : SLayout fmt w) (precise : Bool) (mode : FpRounding) (op : BitVec w) (dst : Fin 32)
    (seed : BitVec w) : Prog :=
  RangeTransfer.program g.lanes
    (fun i a k => sLaneProgram (real := real) (fmt := fmt) precise mode op i a k)
    seed (fun final => SimdReg.writeV dst (fun _ => final))

private def sFrozenLoop {real : Type} [SailReal real] {datasize : Nat}
    (elements : Int) (esize : Nat) (exact : Bool) (rounding : FPRounding)
    (operand : BitVec datasize) (element : BitVec esize) (result : BitVec datasize) :
    SailM (BitVec esize × BitVec datasize) :=
  ((do
    let loop_e_lower := 0
    let loop_e_upper := elements -i 1
    let mut loop_vars := (element, result)
    for e in [loop_e_lower:loop_e_upper:1]i do
      let (element, result) := loop_vars
      loop_vars ← do
        let w__0 ← (Sail.BitVec.castWidth <$> Elem_read operand e esize : SailM (BitVec esize))
        let element := w__0
        let w__1 ← FPCR_read ()
        let w__2 ← FPRoundInt (real := real) element w__1 rounding exact
        let w__3 ← (Elem_set result e esize (Sail.BitVec.castWidth w__2) : SailM (BitVec datasize))
        let result := w__3
        pure (element, result)
    pure loop_vars) : SailM (BitVec esize × BitVec datasize))

private theorem sFrozenLoop_eq {real : Type} [SailReal real] {fmt : Format} {w : Nat}
    (g : SLayout fmt w) (precise : Bool) (mode : FpRounding) (op : BitVec w)
    (init : SCarry fmt w) :
    sFrozenLoop (real := real) g.lanes fmt.bits precise mode.model op init.1 init.2 =
      RangeTransfer.model g.lanes (sLaneModel (real := real) precise mode op) init := by
  obtain ⟨seed, out⟩ := init
  simp only [sFrozenLoop, RangeTransfer.model, sLaneModel, RangeFold.bounds, map_eq_pure_bind,
    bind_assoc, pure_bind, bind_pure, Sail.BitVec.castWidth_eq]

private theorem sLoop_run {real : Type} [SailReal real] [SailReal.Laws real]
    {fmt : Format} {w : Nat} (g : SLayout fmt w)
    (precise : Bool) (mode : FpRounding) (op : BitVec w) (dst : Fin 32)
    (seed : SCarry fmt w) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    EStateM.bind (sFrozenLoop (real := real) g.lanes fmt.bits precise mode.model op
      seed.1 seed.2) (fun result => V_set dst.val w result.2) s =
        (sLoopProgram (real := real) g precise mode op dst seed.2).run s := by
  rw [sFrozenLoop_eq g precise mode op seed]
  apply hRT.model_run g.lanes _ Prod.snd _ (fun _ t => ReadyBtiStep.ExecutionConfig t.regs)
  · exact sLane_run (real := real) g precise mode op
  · exact cfg
  · intro a t ht
    exact hVS.writeV_run dst g.legal (fun _ => a.2) t ht

def sProgram {real : Type} [SailReal real] [SailReal.Laws real] {fmt : Format} {w : Nat}
    (g : SLayout fmt w) (precise : Bool) (mode : FpRounding) (d n : Fin 32) : Prog :=
  checkAdvSimd (.peek (SimdReg.readV n w) (fun op =>
    .choose 4301 (.bits w) (fun seed =>
      .bump 4302 (sLoopProgram (real := real) g precise mode op d seed))))

private def sPhases {real : Type} [SailReal real] {fmt : Format} {w : Nat}
    (g : SLayout fmt w) (precise : Bool) (mode : FpRounding) (d n : Fin 32) : SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let op ← V_read n.val w
  let seed ← undefined_bitvector_at (← occLabel 4301) w
  let element ← undefined_bitvector_at (← occLabel 4302) fmt.bits
  let result ← sFrozenLoop (real := real) g.lanes fmt.bits precise mode.model op element seed
  V_set d.val w result.2

def sExecute {real : Type} [SailReal real] {fmt : Format} {w : Nat} (g : SLayout fmt w)
    (precise : Bool) (mode : FpRounding) (d n : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_unary_fp16_round
    (real := real) d.val w g.lanes fmt.bits precise n.val mode.model

private theorem sExecute_phases {real : Type} [SailReal real] {fmt : Format} {w : Nat}
    (g : SLayout fmt w) (precise : Bool) (mode : FpRounding) (d n : Fin 32) :
    sExecute (real := real) g precise mode d n = sPhases (real := real) g precise mode d n := by
  cases g with
  | halves wide =>
    cases wide <;>
      (unfold sExecute sPhases sFrozenLoop execute_aarch64_instrs_vector_arithmetic_unary_fp16_round
       simp only [map_eq_pure_bind, bind_assoc, pure_bind, bind_pure, Sail.BitVec.castWidth_eq,
         dataSize, Format.bits, Bool.false_eq_true, ↓reduceIte]; rfl)
  | singles wide =>
    cases wide <;>
      (unfold sExecute sPhases sFrozenLoop execute_aarch64_instrs_vector_arithmetic_unary_fp16_round
       simp only [map_eq_pure_bind, bind_assoc, pure_bind, bind_pure, Sail.BitVec.castWidth_eq,
         dataSize, Format.bits, Bool.false_eq_true, ↓reduceIte]; rfl)
  | doubles =>
    unfold sExecute sPhases sFrozenLoop execute_aarch64_instrs_vector_arithmetic_unary_fp16_round
    simp only [map_eq_pure_bind, bind_assoc, pure_bind, bind_pure, Sail.BitVec.castWidth_eq,
      dataSize, Format.bits]; rfl

theorem sExecute_run {real : Type} [SailReal real] [SailReal.Laws real]
    {fmt : Format} {w : Nat} (g : SLayout fmt w)
    (precise : Bool) (mode : FpRounding) (d n : Fin 32) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    sExecute (real := real) g precise mode d n s =
      (sProgram (real := real) g precise mode d n).run s := by
  rw [sExecute_phases, sProgram, ← hSA.checkAdvSimd_run _ s cfg.el0 cfg.noAArch32Above cfg.aa64el0]
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error err t => simp only [sPhases, CheckFPAdvSIMDEnabled64, Bind.bind, EStateM.bind, checked]
  | ok u t =>
    cases u
    have regs := checkAdvSimd_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 checked
    let out := bumpState 4302 (bumpState 4301 t)
    have kept : out.regs = s.regs := regs
    have ready : ReadyBtiStep.ExecutionConfig out.regs := by rwa [kept]
    have read := readV_run n w g.legal t
    simp only [sPhases, CheckFPAdvSIMDEnabled64, Bind.bind, EStateM.bind, checked, read,
      Prog.run, Undef.run, occLabel_run, PreSail.undefined_bitvector_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure]
    exact sLoop_run g precise mode _ d ⟨_, _⟩ out ready

def sAccept (real : Type) [SailReal real] [SailReal.Laws real]
    (site : Nat) (bti current : Bool) (fixed : FpRounding) (precise : Bool)
    {fmt : Format} {w : Nat} (layout : SLayout fmt w) (d n : Fin 32) : Prog :=
  .bump site <| if current then
    .peek fpcrAt (fun fpcr => EodCases.eodW bti (sProgram (real := real) layout precise
      (RI_N.fpcrMode fpcr) d n))
  else EodCases.eodW bti (sProgram (real := real) layout precise fixed d n)

def sVectorProg (real : Type) [SailReal real] [SailReal.Laws real]
    (site : Nat) (bti current half : Bool) (fixed : FpRounding) (precise : Bool)
    (sz q : BitVec 1) (d n : Fin 32) : Prog :=
  if half then
    testRegs (fun r => featureAt r .FEAT_FP16)
      (sAccept real site bti current fixed precise (.halves (q == 1#1)) d n) (eodInvalid bti)
  else if sz == 0#1 then
    sAccept real site bti current fixed precise (.singles (q == 1#1)) d n
  else if q == 1#1 then
    sAccept real site bti current fixed precise .doubles d n
  else eodInvalid bti

theorem sAccept_run
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real]
    (site : Nat) (bti current : Bool) (fixed : FpRounding) (precise : Bool)
    {fmt : Format} {w : Nat} (layout : SLayout fmt w) (d n : Fin 32)
    (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (sAccept real site bti current fixed precise layout d n).run s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ =>
        sExecute (real := real) layout precise
          (if current then RI_N.fpcrMode (fpcrAt s.regs) else fixed) d n) (bumpState site s) := by
  unfold sAccept
  cases current <;>
    simp only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte, Prog.run, bind, EStateM.bind,
      occLabel_run, get, getThe, MonadStateOf.get, EStateM.get]
  all_goals exact (hEod.eod_bind bti _ _ (bumpState site s) hb cfg.aarch64 cfg.aa64el0
    (sExecute_run layout precise _ d n (bumpState site s) cfg)).symm

theorem step_frinta_fp16
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (q : BitVec 1) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round.mask =
      Form.frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round.value)
    (hq : fld word 30 1 = q) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs
        (fun _ r => Register.SEE.set
        Form.frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round.seeIndex r) [.bInt
        .SEE]
        (sVectorProg real 4303 bti false true .tiesAway false 0#1 q
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 7 < segs.length := by change 7 < 16; decide
  let arm := segs[7].get ⟨32, by change 32 < 40; decide⟩
  have hp : word &&& 0xBFFFFC00#32 = 0x2E798800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 7 hseg none 442 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 1 = 0#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have fixed23 : fld word 23 1 = 0#1 := sliceOfMask (lo := 23) (len := 1) hp (by decide)
  have fixed29 : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 23 1) (fld word 29 1)
    (fld word 30 1) _ = _
  rw [hrd, hrn, fixed12, fixed23, fixed29, hq]
  let t : State := { s with regs := Register.SEE.set 442 s.regs }
  change decode_frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round (real :=
    real) rd rn 0#1 0#1 1#1 q t =
    (sVectorProg real 4303 bti false true .tiesAway false 0#1 q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 442 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have bumpRegs (k : Nat) : (bumpState k t).regs = t.regs := rfl
  have b1 (v : BitVec 1) : v = 0#1 ∨ v = 1#1 := by
    have hlt := v.isLt
    rcases (by omega : v.toNat = 0 ∨ v.toNat = 1) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  rcases b1 q with rfl | rfl
  all_goals
    cases hf : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [sVectorProg, testRegs_run, hf,
        Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  all_goals
    first | rw [sAccept_run real _ _ _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round
    simp (config := { decide := true }) only [sExecute, SLayout.lanes, dataSize, Format.bits,
      bumpRegs, HaveFP16Ext, feature_run, hf, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat,
      show (1#1 +++ 1#1 +++ 0#1 : BitVec 3) = 6#3 from rfl,
      show (1#1 +++ 1#1 +++ 1#1 : BitVec 3) = 7#3 from rfl,
      fpcr_read_run, rounding_run, ← RI_N.mode_model, FPDecodeRounding, bind, EStateM.bind, pure,
      EStateM.pure, occLabel_run, undefined_FPRounding, PreSail.internal_pick_at, PreSail.chooseAt,
      get, getThe, MonadStateOf.get, EStateM.get]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_frinti_fp16
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (q : BitVec 1) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round.mask =
      Form.frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round.value)
    (hq : fld word 30 1 = q) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs
        (fun _ r => Register.SEE.set
        Form.frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round.seeIndex r) [.bInt
        .SEE]
        (sVectorProg real 4305 bti true true .tiesEven false 0#1 q
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 7 < segs.length := by change 7 < 16; decide
  let arm := segs[7].get ⟨34, by change 34 < 40; decide⟩
  have hp : word &&& 0xBFFFFC00#32 = 0x2EF99800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 7 hseg none 444 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 1 = 1#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have fixed23 : fld word 23 1 = 1#1 := sliceOfMask (lo := 23) (len := 1) hp (by decide)
  have fixed29 : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 23 1) (fld word 29 1)
    (fld word 30 1) _ = _
  rw [hrd, hrn, fixed12, fixed23, fixed29, hq]
  let t : State := { s with regs := Register.SEE.set 444 s.regs }
  change decode_frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round (real :=
    real) rd rn 1#1 1#1 1#1 q t =
    (sVectorProg real 4305 bti true true .tiesEven false 0#1 q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 444 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have bumpRegs (k : Nat) : (bumpState k t).regs = t.regs := rfl
  have b1 (v : BitVec 1) : v = 0#1 ∨ v = 1#1 := by
    have hlt := v.isLt
    rcases (by omega : v.toNat = 0 ∨ v.toNat = 1) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  rcases b1 q with rfl | rfl
  all_goals
    cases hf : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [sVectorProg, testRegs_run, hf,
        Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  all_goals
    first | rw [sAccept_run real _ _ _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round
    simp (config := { decide := true }) only [sExecute, SLayout.lanes, dataSize, Format.bits,
      bumpRegs, HaveFP16Ext, feature_run, hf, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat,
      show (1#1 +++ 1#1 +++ 0#1 : BitVec 3) = 6#3 from rfl,
      show (1#1 +++ 1#1 +++ 1#1 : BitVec 3) = 7#3 from rfl,
      fpcr_read_run, rounding_run, ← RI_N.mode_model, FPDecodeRounding, bind, EStateM.bind, pure,
      EStateM.pure, occLabel_run, undefined_FPRounding, PreSail.internal_pick_at, PreSail.chooseAt,
      get, getThe, MonadStateOf.get, EStateM.get]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_frintm_fp16
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (q : BitVec 1) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round.mask =
      Form.frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round.value)
    (hq : fld word 30 1 = q) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs
        (fun _ r => Register.SEE.set
        Form.frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round.seeIndex r) [.bInt
        .SEE]
        (sVectorProg real 4307 bti false true .towardNegative false 0#1 q
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 7 < segs.length := by change 7 < 16; decide
  let arm := segs[7].get ⟨36, by change 36 < 40; decide⟩
  have hp : word &&& 0xBFFFFC00#32 = 0x0E799800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 7 hseg none 446 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 1 = 1#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have fixed23 : fld word 23 1 = 0#1 := sliceOfMask (lo := 23) (len := 1) hp (by decide)
  have fixed29 : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 23 1) (fld word 29 1)
    (fld word 30 1) _ = _
  rw [hrd, hrn, fixed12, fixed23, fixed29, hq]
  let t : State := { s with regs := Register.SEE.set 446 s.regs }
  change decode_frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round (real :=
    real) rd rn 1#1 0#1 0#1 q t =
    (sVectorProg real 4307 bti false true .towardNegative false 0#1 q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 446 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have bumpRegs (k : Nat) : (bumpState k t).regs = t.regs := rfl
  have b1 (v : BitVec 1) : v = 0#1 ∨ v = 1#1 := by
    have hlt := v.isLt
    rcases (by omega : v.toNat = 0 ∨ v.toNat = 1) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  rcases b1 q with rfl | rfl
  all_goals
    cases hf : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [sVectorProg, testRegs_run, hf,
        Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  all_goals
    first | rw [sAccept_run real _ _ _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round
    simp (config := { decide := true }) only [sExecute, SLayout.lanes, dataSize, Format.bits,
      bumpRegs, HaveFP16Ext, feature_run, hf, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat,
      show (1#1 +++ 1#1 +++ 0#1 : BitVec 3) = 6#3 from rfl,
      show (1#1 +++ 1#1 +++ 1#1 : BitVec 3) = 7#3 from rfl,
      fpcr_read_run, rounding_run, ← RI_N.mode_model, FPDecodeRounding, bind, EStateM.bind, pure,
      EStateM.pure, occLabel_run, undefined_FPRounding, PreSail.internal_pick_at, PreSail.chooseAt,
      get, getThe, MonadStateOf.get, EStateM.get]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_frintn_fp16
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (q : BitVec 1) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round.mask =
      Form.frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round.value)
    (hq : fld word 30 1 = q) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs
        (fun _ r => Register.SEE.set
        Form.frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round.seeIndex r) [.bInt
        .SEE]
        (sVectorProg real 4309 bti false true .tiesEven false 0#1 q
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 7 < segs.length := by change 7 < 16; decide
  let arm := segs[7].get ⟨38, by change 38 < 40; decide⟩
  have hp : word &&& 0xBFFFFC00#32 = 0x0E798800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 7 hseg none 448 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 1 = 0#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have fixed23 : fld word 23 1 = 0#1 := sliceOfMask (lo := 23) (len := 1) hp (by decide)
  have fixed29 : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 23 1) (fld word 29 1)
    (fld word 30 1) _ = _
  rw [hrd, hrn, fixed12, fixed23, fixed29, hq]
  let t : State := { s with regs := Register.SEE.set 448 s.regs }
  change decode_frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round (real :=
    real) rd rn 0#1 0#1 0#1 q t =
    (sVectorProg real 4309 bti false true .tiesEven false 0#1 q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 448 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have bumpRegs (k : Nat) : (bumpState k t).regs = t.regs := rfl
  have b1 (v : BitVec 1) : v = 0#1 ∨ v = 1#1 := by
    have hlt := v.isLt
    rcases (by omega : v.toNat = 0 ∨ v.toNat = 1) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  rcases b1 q with rfl | rfl
  all_goals
    cases hf : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [sVectorProg, testRegs_run, hf,
        Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  all_goals
    first | rw [sAccept_run real _ _ _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round
    simp (config := { decide := true }) only [sExecute, SLayout.lanes, dataSize, Format.bits,
      bumpRegs, HaveFP16Ext, feature_run, hf, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat,
      show (1#1 +++ 1#1 +++ 0#1 : BitVec 3) = 6#3 from rfl,
      show (1#1 +++ 1#1 +++ 1#1 : BitVec 3) = 7#3 from rfl,
      fpcr_read_run, rounding_run, ← RI_N.mode_model, FPDecodeRounding, bind, EStateM.bind, pure,
      EStateM.pure, occLabel_run, undefined_FPRounding, PreSail.internal_pick_at, PreSail.chooseAt,
      get, getThe, MonadStateOf.get, EStateM.get]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_frintp_fp16
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (q : BitVec 1) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round.mask =
      Form.frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round.value)
    (hq : fld word 30 1 = q) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs
        (fun _ r => Register.SEE.set
        Form.frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round.seeIndex r) [.bInt
        .SEE]
        (sVectorProg real 4311 bti false true .towardPositive false 0#1 q
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 8 < segs.length := by change 8 < 16; decide
  let arm := segs[8].get ⟨0, by change 0 < 42; decide⟩
  have hp : word &&& 0xBFFFFC00#32 = 0x0EF98800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 8 hseg none 450 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 1 = 0#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have fixed23 : fld word 23 1 = 1#1 := sliceOfMask (lo := 23) (len := 1) hp (by decide)
  have fixed29 : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 23 1) (fld word 29 1)
    (fld word 30 1) _ = _
  rw [hrd, hrn, fixed12, fixed23, fixed29, hq]
  let t : State := { s with regs := Register.SEE.set 450 s.regs }
  change decode_frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round (real :=
    real) rd rn 0#1 1#1 0#1 q t =
    (sVectorProg real 4311 bti false true .towardPositive false 0#1 q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 450 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have bumpRegs (k : Nat) : (bumpState k t).regs = t.regs := rfl
  have b1 (v : BitVec 1) : v = 0#1 ∨ v = 1#1 := by
    have hlt := v.isLt
    rcases (by omega : v.toNat = 0 ∨ v.toNat = 1) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  rcases b1 q with rfl | rfl
  all_goals
    cases hf : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [sVectorProg, testRegs_run, hf,
        Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  all_goals
    first | rw [sAccept_run real _ _ _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round
    simp (config := { decide := true }) only [sExecute, SLayout.lanes, dataSize, Format.bits,
      bumpRegs, HaveFP16Ext, feature_run, hf, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat,
      show (1#1 +++ 1#1 +++ 0#1 : BitVec 3) = 6#3 from rfl,
      show (1#1 +++ 1#1 +++ 1#1 : BitVec 3) = 7#3 from rfl,
      fpcr_read_run, rounding_run, ← RI_N.mode_model, FPDecodeRounding, bind, EStateM.bind, pure,
      EStateM.pure, occLabel_run, undefined_FPRounding, PreSail.internal_pick_at, PreSail.chooseAt,
      get, getThe, MonadStateOf.get, EStateM.get]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_frintx_fp16
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (q : BitVec 1) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round.mask =
      Form.frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round.value)
    (hq : fld word 30 1 = q) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs
        (fun _ r => Register.SEE.set
        Form.frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round.seeIndex r) [.bInt
        .SEE]
        (sVectorProg real 4313 bti true true .tiesEven true 0#1 q
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 8 < segs.length := by change 8 < 16; decide
  let arm := segs[8].get ⟨2, by change 2 < 42; decide⟩
  have hp : word &&& 0xBFFFFC00#32 = 0x2E799800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 8 hseg none 452 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 1 = 1#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have fixed23 : fld word 23 1 = 0#1 := sliceOfMask (lo := 23) (len := 1) hp (by decide)
  have fixed29 : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 23 1) (fld word 29 1)
    (fld word 30 1) _ = _
  rw [hrd, hrn, fixed12, fixed23, fixed29, hq]
  let t : State := { s with regs := Register.SEE.set 452 s.regs }
  change decode_frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round (real :=
    real) rd rn 1#1 0#1 1#1 q t =
    (sVectorProg real 4313 bti true true .tiesEven true 0#1 q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 452 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have bumpRegs (k : Nat) : (bumpState k t).regs = t.regs := rfl
  have b1 (v : BitVec 1) : v = 0#1 ∨ v = 1#1 := by
    have hlt := v.isLt
    rcases (by omega : v.toNat = 0 ∨ v.toNat = 1) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  rcases b1 q with rfl | rfl
  all_goals
    cases hf : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [sVectorProg, testRegs_run, hf,
        Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  all_goals
    first | rw [sAccept_run real _ _ _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round
    simp (config := { decide := true }) only [sExecute, SLayout.lanes, dataSize, Format.bits,
      bumpRegs, HaveFP16Ext, feature_run, hf, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat,
      show (1#1 +++ 1#1 +++ 0#1 : BitVec 3) = 6#3 from rfl,
      show (1#1 +++ 1#1 +++ 1#1 : BitVec 3) = 7#3 from rfl,
      fpcr_read_run, rounding_run, ← RI_N.mode_model, FPDecodeRounding, bind, EStateM.bind, pure,
      EStateM.pure, occLabel_run, undefined_FPRounding, PreSail.internal_pick_at, PreSail.chooseAt,
      get, getThe, MonadStateOf.get, EStateM.get]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_frintz_fp16
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (q : BitVec 1) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round.mask =
      Form.frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round.value)
    (hq : fld word 30 1 = q) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs
        (fun _ r => Register.SEE.set
        Form.frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round.seeIndex r) [.bInt
        .SEE]
        (sVectorProg real 4315 bti false true .towardZero false 0#1 q
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 8 < segs.length := by change 8 < 16; decide
  let arm := segs[8].get ⟨4, by change 4 < 42; decide⟩
  have hp : word &&& 0xBFFFFC00#32 = 0x0EF99800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 8 hseg none 454 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 1 = 1#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have fixed23 : fld word 23 1 = 1#1 := sliceOfMask (lo := 23) (len := 1) hp (by decide)
  have fixed29 : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 23 1) (fld word 29 1)
    (fld word 30 1) _ = _
  rw [hrd, hrn, fixed12, fixed23, fixed29, hq]
  let t : State := { s with regs := Register.SEE.set 454 s.regs }
  change decode_frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round (real :=
    real) rd rn 1#1 1#1 0#1 q t =
    (sVectorProg real 4315 bti false true .towardZero false 0#1 q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 454 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have bumpRegs (k : Nat) : (bumpState k t).regs = t.regs := rfl
  have b1 (v : BitVec 1) : v = 0#1 ∨ v = 1#1 := by
    have hlt := v.isLt
    rcases (by omega : v.toNat = 0 ∨ v.toNat = 1) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  rcases b1 q with rfl | rfl
  all_goals
    cases hf : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [sVectorProg, testRegs_run, hf,
        Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  all_goals
    first | rw [sAccept_run real _ _ _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round
    simp (config := { decide := true }) only [sExecute, SLayout.lanes, dataSize, Format.bits,
      bumpRegs, HaveFP16Ext, feature_run, hf, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat,
      show (1#1 +++ 1#1 +++ 0#1 : BitVec 3) = 6#3 from rfl,
      show (1#1 +++ 1#1 +++ 1#1 : BitVec 3) = 7#3 from rfl,
      fpcr_read_run, rounding_run, ← RI_N.mode_model, FPDecodeRounding, bind, EStateM.bind, pure,
      EStateM.pure, occLabel_run, undefined_FPRounding, PreSail.internal_pick_at, PreSail.chooseAt,
      get, getThe, MonadStateOf.get, EStateM.get]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

end IsaWitness.ModelIface.Decode.FormsStep.SimdFpRoundIntHalf
