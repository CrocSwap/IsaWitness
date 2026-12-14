/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatNarrowKernel
public import IsaWitness.ModelIface.Decode.FixedBits

/-! # `FormsStep` for `VectorArithmetic` saturating narrow
    (`VectorArithSatNarrowXtn`; 6 forms; D1005 / D1006) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdReg IsaWitness.Std.VectorLanes
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatResult
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatNarrowKernel
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatNarrowXtn

def hiSize (hi : BitVec 4) : BitVec 2 :=
  if hi.toNat < 2 then 0#2 else if hi.toNat < 4 then 1#2 else if hi.toNat < 8 then 2#2 else 3#2

def laneWidth (hi : BitVec 4) : Int :=
  if hi.toNat < 2 then 8 else if hi.toNat < 4 then 16 else if hi.toNat < 8 then 32 else 64

def amount (hi : BitVec 4) (lo : BitVec 3) : VectorArithSatNarrowKernel.Shift :=
  ⟨2 * laneWidth hi - ((hi +++ lo).toNat : Int), by
    have hb := hi.isLt
    have lb := lo.isLt
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt lb, Nat.shiftLeft_eq]
    simp only [laneWidth, Nat.reducePow]
    split <;> (try split) <;> (try split) <;> omega⟩

private theorem highCases (hi : BitVec 4) :
    hi = 0#4 ∨ hi = 1#4 ∨ hi = 2#4 ∨ hi = 3#4 ∨ hi = 4#4 ∨ hi = 5#4 ∨ hi = 6#4 ∨ hi = 7#4 ∨
    hi = 8#4 ∨ hi = 9#4 ∨ hi = 10#4 ∨ hi = 11#4 ∨ hi = 12#4 ∨ hi = 13#4 ∨ hi = 14#4 ∨
    hi = 15#4 := by
  have bound := hi.isLt
  have values : hi.toNat = 0 ∨ hi.toNat = 1 ∨ hi.toNat = 2 ∨ hi.toNat = 3 ∨ hi.toNat = 4 ∨
      hi.toNat = 5 ∨ hi.toNat = 6 ∨ hi.toNat = 7 ∨ hi.toNat = 8 ∨ hi.toNat = 9 ∨
      hi.toNat = 10 ∨ hi.toNat = 11 ∨ hi.toNat = 12 ∨ hi.toNat = 13 ∨ hi.toNat = 14 ∨
      hi.toNat = 15 := by omega
  simpa only [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow] using values

private theorem width1 : _shl_int_general 8 (HighestSetBit 1#4) = 8 := by decide +kernel
private theorem width2 : _shl_int_general 8 (HighestSetBit 2#4) = 16 := by decide +kernel
private theorem width3 : _shl_int_general 8 (HighestSetBit 3#4) = 16 := by decide +kernel
private theorem width4 : _shl_int_general 8 (HighestSetBit 4#4) = 32 := by decide +kernel
private theorem width5 : _shl_int_general 8 (HighestSetBit 5#4) = 32 := by decide +kernel
private theorem width6 : _shl_int_general 8 (HighestSetBit 6#4) = 32 := by decide +kernel
private theorem width7 : _shl_int_general 8 (HighestSetBit 7#4) = 32 := by decide +kernel

variable [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]

namespace SqxtnScalar

structure Fields where
  size : BitVec 2
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩

def selected  (sz : BitVec 2) : Option (Geometry (8 <<< sz.toNat)) :=
  if sz == 3#2 then none else some (Geometry.scalar sz)

def modelFor  (sz : BitVec 2) (d n : Fin 32) : SailM Unit :=
  match selected sz with
  | none => sailThrow (.Error_Undefined ())
  | some g => Extract.model g false d n

def model (x : Fields) : SailM Unit := modelFor x.size (dst x) (src x)

def prog (x : Fields) : Prog :=
  match selected x.size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some g => satProg (Extract.sites g false) (dst x) (Extract.value g false (dst x) (src x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : selected x.size with
  | none => simp only [model, modelFor, prog, eq]; rfl
  | some g =>
    simp only [model, modelFor, prog, eq]
    exact satResult_run g.legal (Extract.model_run g false (dst x) (src x)) s ready

private theorem decodeFields (d n : BitVec 5) (sz : BitVec 2) (s : State) :
    decode_sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd d n sz 0#1 s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => modelFor sz ⟨d.toNat, d.isLt⟩ ⟨n.toNat, n.isLt⟩) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases bit2_cases sz with rfl | rfl | rfl | rfl
  all_goals
    simp (config := {decide :=
        true}) only [decode_sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd,
        modelFor, selected, hiSize,
      Geometry.scalar, Geometry.vector, Geometry.lanes, LaneShape.scalar, LaneShape.vector,
      Placement.part, Extract.model, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, dataSize, amount, laneWidth, Option.map,
      BitVec.reduceBEq, ArmFull.assert, PreSail.assert, Bool.false_eq_true, Bool.true_eq,
          ↓reduceIte,
      nat, bind, EStateM.bind, pure, EStateM.pure] <;> rfl



theorem step_sqxtnScalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd =
      Form.value Form.sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd)
    (hsize : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
          Form.sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti (prog ⟨size, rn, rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨size, rn,
        rd⟩ _ (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
      ready (Form.seeIndex
          Form.sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd) []))
  let segs := blocks (real := real) pc word
  have hseg : 13 < segs.length := by change 13 < 16; decide
  let arm := segs[13].get ⟨28, by change 28 < 37; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 13 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd
    (fld word 0 5) (fld word 5 5) (fld word 22 2) (fld word 29 1) _ = _
  have fixed29 : fld word 29 1 = 0#1 :=
    (sliceOfMask (lo := 29) (len := 1) pinned (by decide)).trans (by decide)
  rw [hsize, hrn, hrd, fixed29]
  exact decodeFields rd rn size _

end SqxtnScalar

namespace SqxtnVector

structure Fields where
  q : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩

def selected  (sz : BitVec 2) (q : BitVec 1) : Option (Geometry (dataSize (q == 1#1))) :=
  if sz == 3#2 then none else (Layout.fromEncoding sz false).map (Geometry.vector (q == 1#1))

def modelFor  (sz : BitVec 2) (q : BitVec 1) (d n : Fin 32) : SailM Unit :=
  match selected sz q with
  | none => sailThrow (.Error_Undefined ())
  | some g => Extract.model g false d n

def model (x : Fields) : SailM Unit := modelFor x.size x.q (dst x) (src x)

def prog (x : Fields) : Prog :=
  match selected x.size x.q with
  | none => .raise (fun _ => .Error_Undefined ())
  | some g => satProg (Extract.sites g false) (dst x) (Extract.value g false (dst x) (src x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : selected x.size x.q with
  | none => simp only [model, modelFor, prog, eq]; rfl
  | some g =>
    simp only [model, modelFor, prog, eq]
    exact satResult_run g.legal (Extract.model_run g false (dst x) (src x)) s ready

private theorem decodeFields (d n : BitVec 5) (sz : BitVec 2) (q : BitVec 1) (s : State) :
    decode_sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd d n sz 0#1 q s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => modelFor sz q ⟨d.toNat, d.isLt⟩ ⟨n.toNat, n.isLt⟩) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases bit2_cases sz with rfl | rfl | rfl | rfl
  all_goals rcases bit1_cases q with rfl | rfl
  all_goals
    simp (config := {decide :=
        true}) only [decode_sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd,
        modelFor, selected, hiSize,
      Geometry.scalar, Geometry.vector, Geometry.lanes, LaneShape.scalar, LaneShape.vector,
      Placement.part, Extract.model, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, dataSize, amount, laneWidth, Option.map,
      BitVec.reduceBEq, ArmFull.assert, PreSail.assert, Bool.false_eq_true, Bool.true_eq,
          ↓reduceIte,
      nat, bind, EStateM.bind, pure, EStateM.pure] <;> rfl



theorem step_sqxtnVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd =
      Form.value Form.sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd)
    (hq : fld word 30 1 = q)
    (hsize : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
          Form.sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti (prog ⟨q, size, rn, rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨q, size, rn,
        rd⟩ _ (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
      ready (Form.seeIndex
          Form.sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd) []))
  let segs := blocks (real := real) pc word
  have hseg : 13 < segs.length := by change 13 < 16; decide
  let arm := segs[13].get ⟨29, by change 29 < 37; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 13 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd
    (fld word 0 5) (fld word 5 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  have fixed29 : fld word 29 1 = 0#1 :=
    (sliceOfMask (lo := 29) (len := 1) pinned (by decide)).trans (by decide)
  rw [hq, hsize, hrn, hrd, fixed29]
  exact decodeFields rd rn size q _

end SqxtnVector

namespace SqxtunScalar

structure Fields where
  size : BitVec 2
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩

def selected  (sz : BitVec 2) : Option (Geometry (8 <<< sz.toNat)) :=
  if sz == 3#2 then none else some (Geometry.scalar sz)

def modelFor  (sz : BitVec 2) (d n : Fin 32) : SailM Unit :=
  match selected sz with
  | none => sailThrow (.Error_Undefined ())
  | some g => ExtractUnsigned.model g d n

def model (x : Fields) : SailM Unit := modelFor x.size (dst x) (src x)

def prog (x : Fields) : Prog :=
  match selected x.size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some g => satProg (ExtractUnsigned.sites g) (dst x) (ExtractUnsigned.value g (dst x) (src x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : selected x.size with
  | none => simp only [model, modelFor, prog, eq]; rfl
  | some g =>
    simp only [model, modelFor, prog, eq]
    exact satResult_run g.legal (ExtractUnsigned.model_run g (dst x) (src x)) s ready

private theorem decodeFields (d n : BitVec 5) (sz : BitVec 2) (s : State) :
    decode_sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_sisd d n sz s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => modelFor sz ⟨d.toNat, d.isLt⟩ ⟨n.toNat, n.isLt⟩) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases bit2_cases sz with rfl | rfl | rfl | rfl
  all_goals
    simp (config := {decide :=
        true}) only
        [decode_sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_sisd,
        modelFor, selected, hiSize,
      Geometry.scalar, Geometry.vector, Geometry.lanes, LaneShape.scalar, LaneShape.vector,
      Placement.part, ExtractUnsigned.model, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, dataSize, amount, laneWidth, Option.map,
      BitVec.reduceBEq, ArmFull.assert, PreSail.assert, Bool.false_eq_true, Bool.true_eq,
          ↓reduceIte,
      nat, bind, EStateM.bind, pure, EStateM.pure] <;> rfl



theorem step_sqxtunScalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
        Form.sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_sisd =
      Form.value Form.sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_sisd)
    (hsize : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
          Form.sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_sisd) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti (prog ⟨size, rn, rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨size, rn,
        rd⟩ _ (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
      ready (Form.seeIndex
          Form.sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_sisd) []))
  let segs := blocks (real := real) pc word
  have hseg : 13 < segs.length := by change 13 < 16; decide
  let arm := segs[13].get ⟨32, by change 32 < 37; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 13 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_sisd
    (fld word 0 5) (fld word 5 5) (fld word 22 2) _ = _

  rw [hsize, hrn, hrd]
  exact decodeFields rd rn size _

end SqxtunScalar

namespace SqxtunVector

structure Fields where
  q : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩

def selected  (sz : BitVec 2) (q : BitVec 1) : Option (Geometry (dataSize (q == 1#1))) :=
  if sz == 3#2 then none else (Layout.fromEncoding sz false).map (Geometry.vector (q == 1#1))

def modelFor  (sz : BitVec 2) (q : BitVec 1) (d n : Fin 32) : SailM Unit :=
  match selected sz q with
  | none => sailThrow (.Error_Undefined ())
  | some g => ExtractUnsigned.model g d n

def model (x : Fields) : SailM Unit := modelFor x.size x.q (dst x) (src x)

def prog (x : Fields) : Prog :=
  match selected x.size x.q with
  | none => .raise (fun _ => .Error_Undefined ())
  | some g => satProg (ExtractUnsigned.sites g) (dst x) (ExtractUnsigned.value g (dst x) (src x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : selected x.size x.q with
  | none => simp only [model, modelFor, prog, eq]; rfl
  | some g =>
    simp only [model, modelFor, prog, eq]
    exact satResult_run g.legal (ExtractUnsigned.model_run g (dst x) (src x)) s ready

private theorem decodeFields (d n : BitVec 5) (sz : BitVec 2) (q : BitVec 1) (s : State) :
    decode_sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_simd d n sz q s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => modelFor sz q ⟨d.toNat, d.isLt⟩ ⟨n.toNat, n.isLt⟩) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases bit2_cases sz with rfl | rfl | rfl | rfl
  all_goals rcases bit1_cases q with rfl | rfl
  all_goals
    simp (config := {decide :=
        true}) only
        [decode_sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_simd,
        modelFor, selected, hiSize,
      Geometry.scalar, Geometry.vector, Geometry.lanes, LaneShape.scalar, LaneShape.vector,
      Placement.part, ExtractUnsigned.model, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, dataSize, amount, laneWidth, Option.map,
      BitVec.reduceBEq, ArmFull.assert, PreSail.assert, Bool.false_eq_true, Bool.true_eq,
          ↓reduceIte,
      nat, bind, EStateM.bind, pure, EStateM.pure] <;> rfl



theorem step_sqxtunVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
        Form.sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_simd =
      Form.value Form.sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_simd)
    (hq : fld word 30 1 = q)
    (hsize : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
          Form.sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_simd) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti (prog ⟨q, size, rn, rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨q, size, rn,
        rd⟩ _ (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
      ready (Form.seeIndex
          Form.sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_simd) []))
  let segs := blocks (real := real) pc word
  have hseg : 13 < segs.length := by change 13 < 16; decide
  let arm := segs[13].get ⟨33, by change 33 < 37; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 13 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_simd
    (fld word 0 5) (fld word 5 5) (fld word 22 2) (fld word 30 1) _ = _

  rw [hq, hsize, hrn, hrd]
  exact decodeFields rd rn size q _

end SqxtunVector

namespace UqxtnScalar

structure Fields where
  size : BitVec 2
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩

def selected  (sz : BitVec 2) : Option (Geometry (8 <<< sz.toNat)) :=
  if sz == 3#2 then none else some (Geometry.scalar sz)

def modelFor  (sz : BitVec 2) (d n : Fin 32) : SailM Unit :=
  match selected sz with
  | none => sailThrow (.Error_Undefined ())
  | some g => Extract.model g true d n

def model (x : Fields) : SailM Unit := modelFor x.size (dst x) (src x)

def prog (x : Fields) : Prog :=
  match selected x.size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some g => satProg (Extract.sites g true) (dst x) (Extract.value g true (dst x) (src x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : selected x.size with
  | none => simp only [model, modelFor, prog, eq]; rfl
  | some g =>
    simp only [model, modelFor, prog, eq]
    exact satResult_run g.legal (Extract.model_run g true (dst x) (src x)) s ready

private theorem decodeFields (d n : BitVec 5) (sz : BitVec 2) (s : State) :
    decode_uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd d n sz 1#1 s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => modelFor sz ⟨d.toNat, d.isLt⟩ ⟨n.toNat, n.isLt⟩) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases bit2_cases sz with rfl | rfl | rfl | rfl
  all_goals
    simp (config := {decide :=
        true}) only [decode_uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd,
        modelFor, selected, hiSize,
      Geometry.scalar, Geometry.vector, Geometry.lanes, LaneShape.scalar, LaneShape.vector,
      Placement.part, Extract.model, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, dataSize, amount, laneWidth, Option.map,
      BitVec.reduceBEq, ArmFull.assert, PreSail.assert, Bool.false_eq_true, Bool.true_eq,
          ↓reduceIte,
      nat, bind, EStateM.bind, pure, EStateM.pure] <;> rfl



theorem step_uqxtnScalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd =
      Form.value Form.uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd)
    (hsize : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
          Form.uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti (prog ⟨size, rn, rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨size, rn,
        rd⟩ _ (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
      ready (Form.seeIndex
          Form.uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd) []))
  let segs := blocks (real := real) pc word
  have hseg : 13 < segs.length := by change 13 < 16; decide
  let arm := segs[13].get ⟨30, by change 30 < 37; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 13 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd
    (fld word 0 5) (fld word 5 5) (fld word 22 2) (fld word 29 1) _ = _
  have fixed29 : fld word 29 1 = 1#1 :=
    (sliceOfMask (lo := 29) (len := 1) pinned (by decide)).trans (by decide)
  rw [hsize, hrn, hrd, fixed29]
  exact decodeFields rd rn size _

end UqxtnScalar

namespace UqxtnVector

structure Fields where
  q : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩

def selected  (sz : BitVec 2) (q : BitVec 1) : Option (Geometry (dataSize (q == 1#1))) :=
  if sz == 3#2 then none else (Layout.fromEncoding sz false).map (Geometry.vector (q == 1#1))

def modelFor  (sz : BitVec 2) (q : BitVec 1) (d n : Fin 32) : SailM Unit :=
  match selected sz q with
  | none => sailThrow (.Error_Undefined ())
  | some g => Extract.model g true d n

def model (x : Fields) : SailM Unit := modelFor x.size x.q (dst x) (src x)

def prog (x : Fields) : Prog :=
  match selected x.size x.q with
  | none => .raise (fun _ => .Error_Undefined ())
  | some g => satProg (Extract.sites g true) (dst x) (Extract.value g true (dst x) (src x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : selected x.size x.q with
  | none => simp only [model, modelFor, prog, eq]; rfl
  | some g =>
    simp only [model, modelFor, prog, eq]
    exact satResult_run g.legal (Extract.model_run g true (dst x) (src x)) s ready

private theorem decodeFields (d n : BitVec 5) (sz : BitVec 2) (q : BitVec 1) (s : State) :
    decode_uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd d n sz 1#1 q s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => modelFor sz q ⟨d.toNat, d.isLt⟩ ⟨n.toNat, n.isLt⟩) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases bit2_cases sz with rfl | rfl | rfl | rfl
  all_goals rcases bit1_cases q with rfl | rfl
  all_goals
    simp (config := {decide :=
        true}) only [decode_uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd,
        modelFor, selected, hiSize,
      Geometry.scalar, Geometry.vector, Geometry.lanes, LaneShape.scalar, LaneShape.vector,
      Placement.part, Extract.model, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, dataSize, amount, laneWidth, Option.map,
      BitVec.reduceBEq, ArmFull.assert, PreSail.assert, Bool.false_eq_true, Bool.true_eq,
          ↓reduceIte,
      nat, bind, EStateM.bind, pure, EStateM.pure] <;> rfl



theorem step_uqxtnVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd =
      Form.value Form.uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd)
    (hq : fld word 30 1 = q)
    (hsize : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
          Form.uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti (prog ⟨q, size, rn, rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨q, size, rn,
        rd⟩ _ (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
      ready (Form.seeIndex
          Form.uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd) []))
  let segs := blocks (real := real) pc word
  have hseg : 13 < segs.length := by change 13 < 16; decide
  let arm := segs[13].get ⟨31, by change 31 < 37; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 13 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd
    (fld word 0 5) (fld word 5 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  have fixed29 : fld word 29 1 = 1#1 :=
    (sliceOfMask (lo := 29) (len := 1) pinned (by decide)).trans (by decide)
  rw [hq, hsize, hrn, hrd, fixed29]
  exact decodeFields rd rn size q _

end UqxtnVector

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatNarrowXtn
