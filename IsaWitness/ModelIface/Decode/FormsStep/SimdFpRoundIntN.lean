/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.FpRoundIntegralValue
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.RangeTransfer

/-!
# `FormsStep` for SIMD `FRINT32X`, `FRINT32Z`, `FRINT64X`, `FRINT64Z` (4 forms, D963)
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
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.SimdFpRoundIntN
variable [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
variable [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
variable [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
variable [hVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
variable [hRT : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.RangeTransfer.Facts]

private theorem streamingTrap_err (s : State) : ∃ e t, streamingTrap.run s = .error e t := by
  have htake (el : BitVec 2) (u : State) : ∃ e v, (enterStreamingTrap el).run u = .error e v := by
    unfold enterStreamingTrap
    let u1 := bumpState 721 u
    let u2 := bumpState 137 u1
    let u3 := bumpState 6 u2
    obtain ⟨r, hr⟩ := hDraw.undef_pure (.model .«ExceptionRecord»)
      (by intro l st; exact ⟨_, rfl⟩) (nextLabel 721 u) u1
    obtain ⟨sp, hsp⟩ := hDraw.undef_pure (.model .«PASpace»)
      (by intro l st; exact ⟨_, rfl⟩) (nextLabel 137 u1) u2
    obtain ⟨pa, hpa⟩ := hDraw.undef_pure (.bits 56) (by trivial) (nextLabel 6 u2) u3
    obtain ⟨e, v, hv⟩ := (hAE.ae_take el (smTrapRecord r sp pa) u3.regs._PC 0).err u3
    have t1 : bumpState 721 u = u1 := rfl
    have t2 : bumpState 137 u1 = u2 := rfl
    have t3 : bumpState 6 u2 = u3 := rfl
    exact ⟨e, v, by simp only [Prog.run, Call.run, Exc.run, bind, EStateM.bind, occLabel_run,
      t1, hr, t2, hsp, t3, hpa, get, getThe, MonadStateOf.get, EStateM.get, hv]⟩
  unfold streamingTrap
  rw [hSA.askEL2_run]
  split
  · simp only [testRegs_run]
    split <;> exact htake _ _
  · exact htake _ _

theorem checkAdvSimd_regs (s t : State) (h0 : s.regs.PSTATE.EL = EL0)
    (h32 : Regime.noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (h : AArch64_CheckFPAdvSIMDEnabled () s = .ok () t) : t.regs = s.regs := by
  have heq := hSA.checkAdvSimd_run .done s h0 h32 h64
  simp only [EStateM.bind, h, Prog.run, pure, Pure.pure, EStateM.pure] at heq
  rw [checkAdvSimd, ← hSA.checkFpen_run _ s h0 h32 h64] at heq
  cases hfp : AArch64_CheckFPEnabled () s with
  | error e u => simp [EStateM.bind, hfp] at heq
  | ok v u =>
    cases v
    have hregs := hSA.checkFPEnabled_regs s u h0 h32 h64 hfp
    simp only [EStateM.bind, hfp, checkStreaming, testRegs_run] at heq
    split at heq
    · rw [askFullA64_run] at heq
      split at heq
      · simp only [Prog.run, pure, Pure.pure, EStateM.pure, EStateM.Result.ok.injEq,
          true_and] at heq
        subst heq; rw [bumpsState_regs, hregs]
      · obtain ⟨e, w, herr⟩ := streamingTrap_err (BtiStep.bumpsState (fullA64Plan u.regs).2 u)
        rw [herr] at heq; cases heq
    · simp only [Prog.run, pure, Pure.pure, EStateM.pure, EStateM.Result.ok.injEq,
        true_and] at heq
      subst heq; exact hregs

def dataSize (wide : Bool) : Nat := if wide then 128 else 64

theorem dataSize_legal (wide : Bool) : SimdReg.Width (dataSize wide) := by
  cases wide <;> simp [SimdReg.Width, dataSize]

inductive Layout : RI_N.Width → Nat → Type
  | singles (wide : Bool) : Layout .word (dataSize wide)
  | doubles : Layout .doubleword 128

def Layout.lanes {width : RI_N.Width} {w : Nat} : Layout width w → Nat
  | .singles wide => if wide then 4 else 2
  | .doubles => 2

theorem Layout.covers {width : RI_N.Width} {w : Nat} (g : Layout width w) :
    g.lanes * width.format.bits = w := by
  cases g
  · rename_i wide; cases wide <;> rfl
  · rfl

theorem Layout.legal {width : RI_N.Width} {w : Nat} (g : Layout width w) : SimdReg.Width w := by
  cases g
  · exact dataSize_legal _
  · exact dataSize_legal true

private theorem laneBound {width : RI_N.Width} {w : Nat} (g : Layout width w)
    (i : Nat) (inside : i < g.lanes) : (i + 1) * width.format.bits ≤ w := by
  rw [← g.covers]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt inside)

private abbrev Carry (width : RI_N.Width) (w : Nat) := BitVec width.format.bits × BitVec w

private def laneModel {real : Type} [SailReal real] {width : RI_N.Width} {w : Nat}
    (size : RI_N.Width) (mode : FpRounding) (input : BitVec w) (i : Int) (prior : Carry width w) :
    SailM (Carry width w) := do
  let op ← Elem_read input i width.format.bits
  let fpcr ← FPCR_read ()
  let value ← FPRoundIntN (real := real) op fpcr mode.model (size.bits : Int)
  let result ← Elem_set prior.2 i width.format.bits value
  pure (op, result)

def laneProgram {real : Type} [SailReal real] [SailReal.Laws real] {width : RI_N.Width} {w : Nat}
    (size : RI_N.Width) (mode : FpRounding) (input : BitVec w) (i : Nat)
    (prior : BitVec w) (next : BitVec w → Prog) : Prog :=
  .peek fpcrAt (fun fpcr =>
    (RI_N.compute (real := real) width size mode (element input i width.format.bits) fpcr).lower
      (fun value => next (insert prior i width.format.bits value)))

private theorem lane_run {real : Type} [SailReal real] [SailReal.Laws real]
    {width : RI_N.Width} {w : Nat} (g : Layout width w)
    (size : RI_N.Width) (mode : FpRounding) (input : BitVec w) (i : Nat) (inside : i < g.lanes)
    (prior : Carry width w) (m : Carry width w → SailM Unit) (k : BitVec w → Prog) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (next : ∀ v t, ReadyBtiStep.ExecutionConfig t.regs → m v t = (k v.2).run t) :
    EStateM.bind (laneModel (real := real) size mode input i prior) m s =
      (laneProgram (real := real) (width := width) size mode input i prior.2 k).run s := by
  simp only [laneProgram, Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
  let op := element input i width.format.bits
  let arithmetic := RI_N.compute (real := real) width size mode op (fpcrAt s.regs)
  change _ = (arithmetic.lower (fun v => k (insert prior.2 i width.format.bits v))).run s
  rw [Effects.lower_run _ _ _ cfg]
  have same := RI_N.compute_sail (real := real) width size mode op (fpcrAt s.regs)
  change arithmetic.sail = FPRoundIntN (real :=
    real) op (fpcrAt s.regs) mode.model (size.bits : Int)
    at same
  rw [same]
  have read := element_run input i width.format.bits (laneBound g i inside) s
  simp only [laneModel, Bind.bind, EStateM.bind, read, fpcr_read_run,
    show element input i width.format.bits = op from rfl]
  cases h : FPRoundIntN (real := real) op (fpcrAt s.regs) mode.model (size.bits : Int) s with
  | error e t => simp only [h, EStateM.bind]
  | ok v t =>
    have ready := Effects.ready_of_sail_ok arithmetic s cfg v t (by rw [same]; exact h)
    have placed := insert_run prior.2 i width.format.bits v (laneBound g i inside) t
    simp only [h, EStateM.bind, placed, Pure.pure, EStateM.pure]
    exact next (op, insert prior.2 i width.format.bits v) t ready

def loopProgram {real : Type} [SailReal real] [SailReal.Laws real] {width : RI_N.Width} {w : Nat}
    (g : Layout width w) (size : RI_N.Width) (mode : FpRounding) (op : BitVec w) (dst : Fin 32)
    (seed : BitVec w) : Prog :=
  RangeTransfer.program g.lanes
    (fun i a k => laneProgram (real := real) (width := width) size mode op i a k)
    seed (fun final => SimdReg.writeV dst (fun _ => final))

private def frozenLoop {real : Type} [SailReal real] {datasize : Nat}
    (elements : Int) (esize : Nat) (intsize : Nat) (rounding : FPRounding)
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
        let w__2 ← FPRoundIntN (real := real) element w__1 rounding (intsize : Int)
        let w__3 ← (Elem_set result e esize (Sail.BitVec.castWidth w__2) : SailM (BitVec datasize))
        let result := w__3
        pure (element, result)
    pure loop_vars) : SailM (BitVec esize × BitVec datasize))

private theorem frozenLoop_eq {real : Type} [SailReal real] {width : RI_N.Width} {w : Nat}
    (g : Layout width w) (size : RI_N.Width) (mode : FpRounding) (op : BitVec w)
    (init : Carry width w) :
    frozenLoop (real := real) g.lanes width.format.bits size.bits mode.model op init.1 init.2 =
      RangeTransfer.model g.lanes (laneModel (real := real) size mode op) init := by
  obtain ⟨seed, out⟩ := init
  simp only [frozenLoop, RangeTransfer.model, laneModel, RangeFold.bounds, map_eq_pure_bind,
    bind_assoc, pure_bind, bind_pure, Sail.BitVec.castWidth_eq]

private theorem loop_run {real : Type} [SailReal real] [SailReal.Laws real]
    {width : RI_N.Width} {w : Nat} (g : Layout width w)
    (size : RI_N.Width) (mode : FpRounding) (op : BitVec w) (dst : Fin 32)
    (seed : Carry width w) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    EStateM.bind (frozenLoop (real := real) g.lanes width.format.bits size.bits mode.model op
      seed.1 seed.2) (fun result => V_set dst.val w result.2) s =
        (loopProgram (real := real) g size mode op dst seed.2).run s := by
  rw [frozenLoop_eq g size mode op seed]
  apply hRT.model_run g.lanes _ Prod.snd _ (fun _ t => ReadyBtiStep.ExecutionConfig t.regs)
  · exact lane_run (real := real) g size mode op
  · exact cfg
  · intro a t ht
    exact hVS.writeV_run dst g.legal (fun _ => a.2) t ht

def program {real : Type} [SailReal real] [SailReal.Laws real] {width : RI_N.Width} {w : Nat}
    (g : Layout width w) (size : RI_N.Width) (mode : FpRounding) (d n : Fin 32) : Prog :=
  checkAdvSimd (.peek (SimdReg.readV n w) (fun op =>
    .choose 4299 (.bits w) (fun seed =>
      .bump 4300 (loopProgram (real := real) g size mode op d seed))))

private def phases {real : Type} [SailReal real] {width : RI_N.Width} {w : Nat}
    (g : Layout width w) (size : RI_N.Width) (mode : FpRounding) (d n : Fin 32) : SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let op ← V_read n.val w
  let seed ← undefined_bitvector_at (← occLabel 4299) w
  let element ← undefined_bitvector_at (← occLabel 4300) width.format.bits
  let result ← frozenLoop (real := real) g.lanes width.format.bits size.bits mode.model op
    element seed
  V_set d.val w result.2

def execute {real : Type} [SailReal real] {width : RI_N.Width} {w : Nat} (g : Layout width w)
    (size : RI_N.Width) (mode : FpRounding) (d n : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64
    (real := real) d.val w g.lanes width.format.bits size.bits n.val mode.model

private theorem execute_phases {real : Type} [SailReal real] {width : RI_N.Width} {w : Nat}
    (g : Layout width w) (size : RI_N.Width) (mode : FpRounding) (d n : Fin 32) :
    execute (real := real) g size mode d n = phases (real := real) g size mode d n := by
  cases g with
  | singles wide =>
    cases wide <;>
      (unfold execute phases frozenLoop
         execute_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64
       simp only [map_eq_pure_bind, bind_assoc, pure_bind, bind_pure, Sail.BitVec.castWidth_eq,
         dataSize, RI_N.Width.format, Format.bits, Bool.false_eq_true, ↓reduceIte]; rfl)
  | doubles =>
    unfold execute phases frozenLoop
      execute_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64
    simp only [map_eq_pure_bind, bind_assoc, pure_bind, bind_pure, Sail.BitVec.castWidth_eq,
      dataSize, RI_N.Width.format, Format.bits]; rfl

theorem execute_run {real : Type} [SailReal real] [SailReal.Laws real]
    {width : RI_N.Width} {w : Nat} (g : Layout width w)
    (size : RI_N.Width) (mode : FpRounding) (d n : Fin 32) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    execute (real := real) g size mode d n s = (program (real := real) g size mode d n).run s := by
  rw [execute_phases, program, ← hSA.checkAdvSimd_run _ s cfg.el0 cfg.noAArch32Above cfg.aa64el0]
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error err t => simp only [phases, CheckFPAdvSIMDEnabled64, Bind.bind, EStateM.bind, checked]
  | ok u t =>
    cases u
    have regs := checkAdvSimd_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 checked
    let out := bumpState 4300 (bumpState 4299 t)
    have kept : out.regs = s.regs := regs
    have ready : ReadyBtiStep.ExecutionConfig out.regs := by rwa [kept]
    have read := readV_run n w g.legal t
    simp only [phases, CheckFPAdvSIMDEnabled64, Bind.bind, EStateM.bind, checked, read,
      Prog.run, Undef.run, occLabel_run, PreSail.undefined_bitvector_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure]
    exact loop_run g size mode _ d ⟨_, _⟩ out ready

def accept (real : Type) [SailReal real] [SailReal.Laws real]
    (bti current : Bool) (size : RI_N.Width) {width : RI_N.Width} {w : Nat}
    (layout : Layout width w) (d n : Fin 32) : Prog :=
  if current then
    .peek fpcrAt (fun fpcr => EodCases.eodW bti (program (real := real) layout size
      (RI_N.fpcrMode fpcr) d n))
  else EodCases.eodW bti (program (real := real) layout size .towardZero d n)

def vectorProg (real : Type) [SailReal real] [SailReal.Laws real]
    (bti current : Bool) (size : RI_N.Width) (sz q : BitVec 1) (d n : Fin 32) : Prog :=
  testRegs (fun r => featureAt r .FEAT_FRINTTS)
    (if sz == 0#1 then accept real bti current size (.singles (q == 1#1)) d n
     else if q == 1#1 then accept real bti current size .doubles d n else eodInvalid bti)
    (eodInvalid bti)

private theorem accept_run
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real]
    (bti current : Bool) (size : RI_N.Width) {width : RI_N.Width} {w : Nat}
    (layout : Layout width w) (d n : Fin 32) (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (accept real bti current size layout d n).run s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ =>
        execute (real := real) layout size (RI_N.mode current (fpcrAt s.regs)) d n) s := by
  unfold accept RI_N.mode
  cases current <;>
    simp only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte, Prog.run, bind, EStateM.bind,
      get, getThe, MonadStateOf.get, EStateM.get]
  all_goals exact (hEod.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0
    (execute_run layout size _ d n s cfg)).symm

theorem step_frint32x_simd
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (q sz : BitVec 1) (rn rd : BitVec 5) (s : State)
    (ready : UserReady
      Form.frint32x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64 s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.frint32x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64.mask =
      Form.frint32x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64.value)
    (hq : fld word 30 1 = q) (hsz : fld word 22 1 = sz)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs
        (fun _ r => Register.SEE.set
        Form.frint32x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64.seeIndex
          r) [.bInt .SEE]
        (vectorProg real bti true .word sz q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 7 < segs.length := by change 7 < 16; decide
  let arm := segs[7].get ⟨24, by change 24 < 40; decide⟩
  have hp : word &&& 0xBFBFFC00#32 = 0x2E21E800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 7 hseg none 434 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 1 = 0#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have fixed29 : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_frint32x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64
    (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 22 1) (fld word 29 1)
    (fld word 30 1) _ = _
  rw [hrd, hrn, fixed12, hsz, fixed29, hq]
  let t : State := { s with regs := Register.SEE.set 434 s.regs }
  change decode_frint32x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64
    (real := real) rd rn 0#1 sz 1#1 q t =
    (vectorProg real bti true .word sz q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 434 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have b1 (v : BitVec 1) : v = 0#1 ∨ v = 1#1 := by
    have hlt := v.isLt
    rcases (by omega : v.toNat = 0 ∨ v.toNat = 1) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  rcases b1 q with rfl | rfl <;> rcases b1 sz with rfl | rfl
  all_goals
    cases hf : featureAt t.regs .FEAT_FRINTTS <;>
      simp (config := { decide := true }) only [vectorProg, testRegs_run, hf,
        Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  all_goals
    first | rw [accept_run real _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_frint32x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64
    simp (config := { decide := true }) only [execute, Layout.lanes, dataSize,
      RI_N.Width.format, Format.bits, IntSize.bits, RI_N.mode, Bool.false_eq_true, Bool.true_eq,
      ↓reduceIte, nat, HaveFrintExt, feature_run, hf, fpcr_read_run, rounding_run,
      ← RI_N.mode_model, bind, EStateM.bind, pure, EStateM.pure]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_frint32z_simd
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (q sz : BitVec 1) (rn rd : BitVec 5) (s : State)
    (ready : UserReady
      Form.frint32z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64 s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.frint32z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64.mask =
      Form.frint32z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64.value)
    (hq : fld word 30 1 = q) (hsz : fld word 22 1 = sz)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs
        (fun _ r => Register.SEE.set
        Form.frint32z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64.seeIndex
          r) [.bInt .SEE]
        (vectorProg real bti false .word sz q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 7 < segs.length := by change 7 < 16; decide
  let arm := segs[7].get ⟨25, by change 25 < 40; decide⟩
  have hp : word &&& 0xBFBFFC00#32 = 0x0E21E800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 7 hseg none 435 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 1 = 0#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have fixed29 : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_frint32z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64
    (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 22 1) (fld word 29 1)
    (fld word 30 1) _ = _
  rw [hrd, hrn, fixed12, hsz, fixed29, hq]
  let t : State := { s with regs := Register.SEE.set 435 s.regs }
  change decode_frint32z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64
    (real := real) rd rn 0#1 sz 0#1 q t =
    (vectorProg real bti false .word sz q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 435 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have b1 (v : BitVec 1) : v = 0#1 ∨ v = 1#1 := by
    have hlt := v.isLt
    rcases (by omega : v.toNat = 0 ∨ v.toNat = 1) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  rcases b1 q with rfl | rfl <;> rcases b1 sz with rfl | rfl
  all_goals
    cases hf : featureAt t.regs .FEAT_FRINTTS <;>
      simp (config := { decide := true }) only [vectorProg, testRegs_run, hf,
        Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  all_goals
    first | rw [accept_run real _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_frint32z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64
    simp (config := { decide := true }) only [execute, Layout.lanes, dataSize,
      RI_N.Width.format, Format.bits, IntSize.bits, RI_N.mode, Bool.false_eq_true, Bool.true_eq,
      ↓reduceIte, nat, HaveFrintExt, feature_run, hf, fpcr_read_run, rounding_run,
      ← RI_N.mode_model, bind, EStateM.bind, pure, EStateM.pure]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_frint64x_simd
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (q sz : BitVec 1) (rn rd : BitVec 5) (s : State)
    (ready : UserReady
      Form.frint64x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64 s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.frint64x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64.mask =
      Form.frint64x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64.value)
    (hq : fld word 30 1 = q) (hsz : fld word 22 1 = sz)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs
        (fun _ r => Register.SEE.set
        Form.frint64x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64.seeIndex
          r) [.bInt .SEE]
        (vectorProg real bti true .doubleword sz q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat,
          rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 7 < segs.length := by change 7 < 16; decide
  let arm := segs[7].get ⟨26, by change 26 < 40; decide⟩
  have hp : word &&& 0xBFBFFC00#32 = 0x2E21F800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 7 hseg none 436 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 1 = 1#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have fixed29 : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_frint64x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64
    (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 22 1) (fld word 29 1)
    (fld word 30 1) _ = _
  rw [hrd, hrn, fixed12, hsz, fixed29, hq]
  let t : State := { s with regs := Register.SEE.set 436 s.regs }
  change decode_frint64x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64
    (real := real) rd rn 1#1 sz 1#1 q t =
    (vectorProg real bti true .doubleword sz q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 436 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have b1 (v : BitVec 1) : v = 0#1 ∨ v = 1#1 := by
    have hlt := v.isLt
    rcases (by omega : v.toNat = 0 ∨ v.toNat = 1) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  rcases b1 q with rfl | rfl <;> rcases b1 sz with rfl | rfl
  all_goals
    cases hf : featureAt t.regs .FEAT_FRINTTS <;>
      simp (config := { decide := true }) only [vectorProg, testRegs_run, hf,
        Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  all_goals
    first | rw [accept_run real _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_frint64x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64
    simp (config := { decide := true }) only [execute, Layout.lanes, dataSize,
      RI_N.Width.format, Format.bits, IntSize.bits, RI_N.mode, Bool.false_eq_true, Bool.true_eq,
      ↓reduceIte, nat, HaveFrintExt, feature_run, hf, fpcr_read_run, rounding_run,
      ← RI_N.mode_model, bind, EStateM.bind, pure, EStateM.pure]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_frint64z_simd
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (q sz : BitVec 1) (rn rd : BitVec 5) (s : State)
    (ready : UserReady
      Form.frint64z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64 s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.frint64z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64.mask =
      Form.frint64z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64.value)
    (hq : fld word 30 1 = q) (hsz : fld word 22 1 = sz)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs
        (fun _ r => Register.SEE.set
        Form.frint64z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64.seeIndex
          r) [.bInt .SEE]
        (vectorProg real bti false .doubleword sz q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat,
          rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 7 < segs.length := by change 7 < 16; decide
  let arm := segs[7].get ⟨27, by change 27 < 40; decide⟩
  have hp : word &&& 0xBFBFFC00#32 = 0x0E21F800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 7 hseg none 437 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 1 = 1#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have fixed29 : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_frint64z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64
    (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 22 1) (fld word 29 1)
    (fld word 30 1) _ = _
  rw [hrd, hrn, fixed12, hsz, fixed29, hq]
  let t : State := { s with regs := Register.SEE.set 437 s.regs }
  change decode_frint64z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64
    (real := real) rd rn 1#1 sz 0#1 q t =
    (vectorProg real bti false .doubleword sz q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 437 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have b1 (v : BitVec 1) : v = 0#1 ∨ v = 1#1 := by
    have hlt := v.isLt
    rcases (by omega : v.toNat = 0 ∨ v.toNat = 1) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  rcases b1 q with rfl | rfl <;> rcases b1 sz with rfl | rfl
  all_goals
    cases hf : featureAt t.regs .FEAT_FRINTTS <;>
      simp (config := { decide := true }) only [vectorProg, testRegs_run, hf,
        Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  all_goals
    first | rw [accept_run real _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_frint64z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64
    simp (config := { decide := true }) only [execute, Layout.lanes, dataSize,
      RI_N.Width.format, Format.bits, IntSize.bits, RI_N.mode, Bool.false_eq_true, Bool.true_eq,
      ↓reduceIte, nat, HaveFrintExt, feature_run, hf, fpcr_read_run, rounding_run,
      ← RI_N.mode_model, bind, EStateM.bind, pure, EStateM.pure]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

end IsaWitness.ModelIface.Decode.FormsStep.SimdFpRoundIntN
