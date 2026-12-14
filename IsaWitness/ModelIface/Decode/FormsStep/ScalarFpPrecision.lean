/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.FpSimdPrecisionValue

/-!
# `FormsStep` for FP precision conversion forms (5 forms, D963)

Covers:
- `Fcvt` (scalar FP-to-FP precision convert, see 275)
- `Fcvtl` (SIMD widen FP, see 298)
- `Fcvtn` (SIMD narrow FP, see 331)
- `Fcvtxn` SISD & SIMD (odd-rounding narrow FP, see 332 & 333)
-/

@[expose] public noncomputable section
open Sail Sail.SailReal Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.FpKit
open IsaWitness.ModelIface.Decode.FormsStep.FpPrecisionValue
open IsaWitness.ModelIface.Decode.FormsStep.FpSimdPrecisionValue
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.ScalarFpPrecision

variable [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
variable [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
variable [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
variable [hVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
variable [hRT : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.RangeTransfer.Facts]

private theorem bit1_cases (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by
  have hlt := b.isLt
  rcases (by omega : b.toNat = 0 ∨ b.toNat = 1) with h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (BitVec.eq_of_toNat_eq h)

def fcvtFormats (ftype opc : BitVec 2) : Option (Format × Format) := do
  let src ← Format.select ftype
  let dst ← Format.select opc
  if src.bits == dst.bits then none else pure (src, dst)

def fcvtBody (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    (ftype opc : BitVec 2) (rn rd : BitVec 5) : Prog :=
  match fcvtFormats ftype opc with
  | none => eodInvalid bti
  | some (src, dst) =>
    EodCases.eodW bti (FpPrecisionValue.program (real := real) src dst
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)

private theorem fcvtValid_run
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    (src dst : Format) (rn rd : BitVec 5) (s : State)
    (hb : featureAt s.regs .FEAT_BTI = bti) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (EodCases.eodW bti (FpPrecisionValue.program (real := real) src dst
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => FpPrecisionValue.execute (real := real) src dst
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩) s :=
  (hEod.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0
    (FpPrecisionValue.execute_run src dst ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ s cfg)).symm

private def bfcvtGuard : Guard := .slice 10 22 497872#22

theorem step_fcvt
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (ftype opc : BitVec 2) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.fcvt_float_aarch64_instrs_float_convert_fp s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.fcvt_float_aarch64_instrs_float_convert_fp.mask =
      Form.fcvt_float_aarch64_instrs_float_convert_fp.value)
    (hnb : fld word 10 22 ≠ 497872#22)
    (hftype : fld word 22 2 = ftype) (hopc : fld word 15 2 = opc)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.fcvt_float_aarch64_instrs_float_convert_fp.seeIndex r) [.bInt .SEE]
        (fcvtBody real bti ftype opc rn rd)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 3 < segs.length := by change 3 < 16; decide
  let arm := segs[3].get ⟨21, by change 21 < 43; decide⟩
  have hp : word &&& 0xff3e7c00#32 = 0x1e224000#32 := pinned
  have hrej : Rejects word [bfcvtGuard] := by
    intro g hg
    rcases List.mem_singleton.mp hg with rfl
    apply Bool.eq_false_iff.mpr
    intro m
    simp only [bfcvtGuard, Guard.test, beq_iff_eq] at m
    exact hnb m
  have hroute := decodeCertifiedWith (real := real) pc s 3 hseg none 275 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    [bfcvtGuard] hrej (by decide +kernel) rfl
  rw [hroute]
  change decode_fcvt_float_aarch64_instrs_float_convert_fp (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 15 2) (fld word 22 2) _ = _
  rw [hrd, hrn, hopc, hftype]
  let t : State := { s with regs := Register.SEE.set 275 s.regs }
  change decode_fcvt_float_aarch64_instrs_float_convert_fp (real := real) rd rn opc ftype t =
    (fcvtBody real bti ftype opc rn rd).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 275 []
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals rcases format_cases opc with rfl | rfl | rfl | rfl
  all_goals
    simp (config := { decide := true }) only [fcvtBody, fcvtFormats, Format.select, Format.bits,
      BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte,
      bind, pure, Option.bind]
    first | rw [fcvtValid_run real _ _ _ _ _ t hb cfg] | rw [eodInvalid_run _ _ hb cfg]
  all_goals
    unfold decode_fcvt_float_aarch64_instrs_float_convert_fp
    simp (config := { decide := true }) only [FpPrecisionValue.execute, Format.bits, nat,
      Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure] <;>
      first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

def widenLayout (sz : BitVec 1) : Widen.Layout :=
  if sz == 0#1 then .halfToSingle else .singleToDouble

def fcvtlBody (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    (q sz : BitVec 1) (rn rd : BitVec 5) : Prog :=
  EodCases.eodW bti (Widen.program (real := real) (widenLayout sz) (q == 1#1)
    ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)

theorem step_fcvtl
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (q sz : BitVec 1) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.fcvtl_advsimd_aarch64_instrs_vector_arithmetic_unary_float_widen s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.fcvtl_advsimd_aarch64_instrs_vector_arithmetic_unary_float_widen.mask =
      Form.fcvtl_advsimd_aarch64_instrs_vector_arithmetic_unary_float_widen.value)
    (hq : fld word 30 1 = q) (hsz : fld word 22 1 = sz)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.fcvtl_advsimd_aarch64_instrs_vector_arithmetic_unary_float_widen.seeIndex r)
        [.bInt .SEE] (fcvtlBody real bti q sz rn rd)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 4 < segs.length := by change 4 < 16; decide
  let arm := segs[4].get ⟨1, by change 1 < 41; decide⟩
  have hp : word &&& 0xbfbffc00#32 = 0x0e217800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 4 hseg none 298 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  change decode_fcvtl_advsimd_aarch64_instrs_vector_arithmetic_unary_float_widen (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 22 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hsz, hq]
  let t : State := { s with regs := Register.SEE.set 298 s.regs }
  change decode_fcvtl_advsimd_aarch64_instrs_vector_arithmetic_unary_float_widen (real := real)
    rd rn sz q t = (fcvtlBody real bti q sz rn rd).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 298 []
  have tailRun : (fcvtlBody real bti q sz rn rd).run t =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => Widen.execute (real := real) (widenLayout sz) (q == 1#1)
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩) t :=
    (hEod.eod_bind bti _ _ t hb cfg.aarch64 cfg.aa64el0
      (Widen.execute_run (widenLayout sz) (q == 1#1)
        ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ t cfg)).symm
  rw [tailRun]
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases bit1_cases q with rfl | rfl <;> rcases bit1_cases sz with rfl | rfl <;>
    simp (config := { decide := true }) only
      [decode_fcvtl_advsimd_aarch64_instrs_vector_arithmetic_unary_float_widen,
       Widen.execute, Widen.Layout.source, Widen.Layout.lanes, widenLayout,
       nat, Format.bits, ArmFull.assert, PreSail.assert, bind_assoc, pure_bind,
       BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq, ↓reduceIte] <;> rfl

def narrowLayout (sz : BitVec 1) : Narrow.Layout :=
  if sz == 0#1 then .singleToHalf else .doubleToSingle

def fcvtnBody (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    (q sz : BitVec 1) (rn rd : BitVec 5) : Prog :=
  EodCases.eodW bti (Narrow.program (real := real) (narrowLayout sz) (q == 1#1)
    ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)

theorem step_fcvtn
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (q sz : BitVec 1) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.fcvtn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_narrow s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.fcvtn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_narrow.mask =
      Form.fcvtn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_narrow.value)
    (hq : fld word 30 1 = q) (hsz : fld word 22 1 = sz)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.fcvtn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_narrow.seeIndex r)
        [.bInt .SEE] (fcvtnBody real bti q sz rn rd)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 4 < segs.length := by change 4 < 16; decide
  let arm := segs[4].get ⟨34, by change 34 < 41; decide⟩
  have hp : word &&& 0xbfbffc00#32 = 0x0e216800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 4 hseg none 331 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  change decode_fcvtn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_narrow (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 22 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hsz, hq]
  let t : State := { s with regs := Register.SEE.set 331 s.regs }
  change decode_fcvtn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_narrow (real := real)
    rd rn sz q t = (fcvtnBody real bti q sz rn rd).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 331 []
  have tailRun : (fcvtnBody real bti q sz rn rd).run t =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => Narrow.execute (real := real) (narrowLayout sz) (q == 1#1)
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩) t :=
    (hEod.eod_bind bti _ _ t hb cfg.aarch64 cfg.aa64el0
      (Narrow.execute_run (narrowLayout sz) (q == 1#1)
        ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ t cfg)).symm
  rw [tailRun]
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases bit1_cases q with rfl | rfl <;> rcases bit1_cases sz with rfl | rfl <;>
    simp (config := { decide := true }) only
      [decode_fcvtn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_narrow,
       Narrow.execute, Narrow.Layout.dest, Narrow.Layout.lanes, narrowLayout,
       nat, Format.bits, ArmFull.assert, PreSail.assert, bind_assoc, pure_bind,
       BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq, ↓reduceIte] <;> rfl

def fcvtxnBody (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    (g : OddNarrow.Shape) (sz : BitVec 1) (rn rd : BitVec 5) : Prog :=
  if sz == 1#1 then
    EodCases.eodW bti (OddNarrow.program (real := real) g ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  else eodInvalid bti

private theorem oddValid_run
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    (g : OddNarrow.Shape) (rn rd : BitVec 5) (s : State)
    (hb : featureAt s.regs .FEAT_BTI = bti) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (EodCases.eodW bti (OddNarrow.program (real := real) g
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => OddNarrow.execute (real := real) g ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩) s :=
  (hEod.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0
    (OddNarrow.execute_run g ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ s cfg)).symm

theorem step_fcvtxn_sisd
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (sz : BitVec 1) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_sisd.mask =
      Form.fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_sisd.value)
    (hsz : fld word 22 1 = sz) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_sisd.seeIndex r)
        [.bInt .SEE] (fcvtxnBody real bti .scalar sz rn rd)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 4 < segs.length := by change 4 < 16; decide
  let arm := segs[4].get ⟨35, by change 35 < 41; decide⟩
  have hp : word &&& 0xffbffc00#32 = 0x7e216800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 4 hseg none 332 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  change decode_fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_sisd (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 22 1) _ = _
  rw [hrd, hrn, hsz]
  let t : State := { s with regs := Register.SEE.set 332 s.regs }
  change decode_fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_sisd (real := real)
    rd rn sz t = (fcvtxnBody real bti .scalar sz rn rd).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 332 []
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases bit1_cases sz with rfl | rfl
  all_goals
    simp (config := { decide := true }) only [fcvtxnBody, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
    first | rw [oddValid_run real _ _ _ _ t hb cfg] | rw [eodInvalid_run _ _ hb cfg]
    unfold decode_fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_sisd
    simp (config := { decide := true }) only [OddNarrow.execute, OddNarrow.Shape.lanes,
      OddNarrow.Shape.width, OddNarrow.Shape.part, nat, Bool.false_eq_true, Bool.true_eq,
      ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_fcvtxn_simd
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (q sz : BitVec 1) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_simd.mask =
      Form.fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_simd.value)
    (hq : fld word 30 1 = q) (hsz : fld word 22 1 = sz)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_simd.seeIndex r)
        [.bInt .SEE] (fcvtxnBody real bti (.vector (q == 1#1)) sz rn rd)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 4 < segs.length := by change 4 < 16; decide
  let arm := segs[4].get ⟨36, by change 36 < 41; decide⟩
  have hp : word &&& 0xbfbffc00#32 = 0x2e216800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 4 hseg none 333 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  change decode_fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_simd (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 22 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hsz, hq]
  let t : State := { s with regs := Register.SEE.set 333 s.regs }
  change decode_fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_simd (real := real)
    rd rn sz q t = (fcvtxnBody real bti (.vector (q == 1#1)) sz rn rd).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 333 []
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases bit1_cases q with rfl | rfl <;> rcases bit1_cases sz with rfl | rfl
  all_goals
    simp (config := { decide := true }) only [fcvtxnBody, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
    first | rw [oddValid_run real _ _ _ _ t hb cfg] | rw [eodInvalid_run _ _ hb cfg]
    unfold decode_fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_simd
    simp (config := { decide := true }) only [OddNarrow.execute, OddNarrow.Shape.lanes,
      OddNarrow.Shape.width, OddNarrow.Shape.part, nat, Bool.false_eq_true, Bool.true_eq,
      ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

end IsaWitness.ModelIface.Decode.FormsStep.ScalarFpPrecision
