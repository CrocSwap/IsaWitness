/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunSimdSteps

/-! Vector AND, BIC, ORR, ORN, EOR, NOT, BSL, BIT and BIF, and ORR, BIC and MVNI with a constant: which value each instruction writes, and that the model's
program writes it. Facts about Arm alone. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.TwoRunSimdSteps
open Sail ArmFull
open IsaWitness.Std IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

open VectorLogical
private theorem narrowBits {w : Nat} (v : BitVec w) (h : w ≤ 64) :
    (v.zeroExtend 128).extractLsb' 64 64 = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have off := BitVec.getLsbD_of_ge v (64 + j) (by omega)
  simp only [BitVec.getLsbD_extractLsb', BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, off]
  simp

-- In the model: VectorLogical/Data.lean:861, Table0.lean:87. Table inlines sizedExecSpec.

def eorExec := IsaWitness.Forms.Impl.VectorResult.sizedExecSpec
  VectorLogical.Eor.sites VectorLogical.Eor.dst VectorLogical.Eor.value VectorLogical.Eor.value_reads

theorem eor_cases :
    VectorLogical.Eor.data.cases = IsaWitness.Forms.Impl.BtiStep.cases eorExec VectorLogical.Eor.form.seeIndex [4003] := rfl

theorem eor_program (x : VectorLogical.Eor.Fields) :
    eorExec.prog x = IsaWitness.Forms.Impl.VectorResult.prog (VectorLogical.Eor.sites x) x.rd.toFin (VectorLogical.Eor.value x) := rfl

theorem eorV_high (v : Bank) (x : VectorLogical.Eor.Fields) (h : VectorLogical.Eor.wide x = false) :
    (eorV v x).extractLsb' 64 64 = 0 := by
  unfold eorV
  apply narrowBits
  rw [h]
  decide


-- In the model: VectorLogical/Data.lean:802, Table0.lean:199. Table inlines sizedExecSpec.

def andExec := IsaWitness.Forms.Impl.VectorResult.sizedExecSpec
  VectorLogical.And.sites VectorLogical.And.dst VectorLogical.And.value VectorLogical.And.value_reads

theorem and_cases :
    VectorLogical.And.data.cases = IsaWitness.Forms.Impl.BtiStep.cases andExec VectorLogical.And.form.seeIndex [] := rfl

theorem and_program (x : VectorLogical.And.Fields) :
    andExec.prog x = IsaWitness.Forms.Impl.VectorResult.prog (VectorLogical.And.sites x) x.rd.toFin (VectorLogical.And.value x) := rfl

def andV (v : Bank) (x : VectorLogical.And.Fields) : BitVec 128 :=
  let wide := VectorLogical.And.wide x
  let l := sliceV v (VectorLogical.And.srcN x) wide
  let r := sliceV v (VectorLogical.And.srcM x) wide
  (l &&& r).zeroExtend 128

theorem andV_value (s : State) (x : VectorLogical.And.Fields) :
    (VectorLogical.And.value x s.regs).zeroExtend 128 = andV (bank s) x := by
  simp [VectorLogical.And.value, maskValue, readSlice, andV]

theorem andV_high (v : Bank) (x : VectorLogical.And.Fields) (h : VectorLogical.And.wide x = false) :
    (andV v x).extractLsb' 64 64 = 0 := by
  unfold andV
  apply narrowBits
  rw [h]
  decide


-- In the model: VectorLogical/Data.lean:944, Table0.lean:182. Table inlines sizedExecSpec.

def orrRegExec := IsaWitness.Forms.Impl.VectorResult.sizedExecSpec
  VectorLogical.OrrReg.sites VectorLogical.OrrReg.dst VectorLogical.OrrReg.value VectorLogical.OrrReg.value_reads

theorem orrReg_cases :
    VectorLogical.OrrReg.data.cases = IsaWitness.Forms.Impl.BtiStep.cases orrRegExec VectorLogical.OrrReg.form.seeIndex [] := rfl

theorem orrReg_program (x : VectorLogical.OrrReg.Fields) :
    orrRegExec.prog x = IsaWitness.Forms.Impl.VectorResult.prog (VectorLogical.OrrReg.sites x) x.rd.toFin (VectorLogical.OrrReg.value x) := rfl

def orrRegV (v : Bank) (x : VectorLogical.OrrReg.Fields) : BitVec 128 :=
  let wide := VectorLogical.OrrReg.wide x
  let l := sliceV v (VectorLogical.OrrReg.srcN x) wide
  let r := sliceV v (VectorLogical.OrrReg.srcM x) wide
  (l ||| r).zeroExtend 128

theorem orrRegV_value (s : State) (x : VectorLogical.OrrReg.Fields) :
    (VectorLogical.OrrReg.value x s.regs).zeroExtend 128 = orrRegV (bank s) x := by
  simp [VectorLogical.OrrReg.value, maskValue, readSlice, orrRegV]

theorem orrRegV_high (v : Bank) (x : VectorLogical.OrrReg.Fields) (h : VectorLogical.OrrReg.wide x = false) :
    (orrRegV v x).extractLsb' 64 64 = 0 := by
  unfold orrRegV
  apply narrowBits
  rw [h]
  decide


-- In the model: VectorLogical/Data.lean:829, Table0.lean:117. Table inlines sizedExecSpec.

def bicRegExec := IsaWitness.Forms.Impl.VectorResult.sizedExecSpec
  VectorLogical.BicReg.sites VectorLogical.BicReg.dst VectorLogical.BicReg.value VectorLogical.BicReg.value_reads

theorem bicReg_cases :
    VectorLogical.BicReg.data.cases = IsaWitness.Forms.Impl.BtiStep.cases bicRegExec VectorLogical.BicReg.form.seeIndex [] := rfl

theorem bicReg_program (x : VectorLogical.BicReg.Fields) :
    bicRegExec.prog x = IsaWitness.Forms.Impl.VectorResult.prog (VectorLogical.BicReg.sites x) x.rd.toFin (VectorLogical.BicReg.value x) := rfl

def bicRegV (v : Bank) (x : VectorLogical.BicReg.Fields) : BitVec 128 :=
  let wide := VectorLogical.BicReg.wide x
  let l := sliceV v (VectorLogical.BicReg.srcN x) wide
  let r := sliceV v (VectorLogical.BicReg.srcM x) wide
  (l &&& ~~~r).zeroExtend 128

theorem bicRegV_value (s : State) (x : VectorLogical.BicReg.Fields) :
    (VectorLogical.BicReg.value x s.regs).zeroExtend 128 = bicRegV (bank s) x := by
  simp [VectorLogical.BicReg.value, maskValue, readSlice, bicRegV]

theorem bicRegV_high (v : Bank) (x : VectorLogical.BicReg.Fields) (h : VectorLogical.BicReg.wide x = false) :
    (bicRegV v x).extractLsb' 64 64 = 0 := by
  unfold bicRegV
  apply narrowBits
  rw [h]
  decide


-- In the model: VectorLogical/Data.lean:917, Table0.lean:134. Table inlines sizedExecSpec.

def ornExec := IsaWitness.Forms.Impl.VectorResult.sizedExecSpec
  VectorLogical.Orn.sites VectorLogical.Orn.dst VectorLogical.Orn.value VectorLogical.Orn.value_reads

theorem orn_cases :
    VectorLogical.Orn.data.cases = IsaWitness.Forms.Impl.BtiStep.cases ornExec VectorLogical.Orn.form.seeIndex [] := rfl

theorem orn_program (x : VectorLogical.Orn.Fields) :
    ornExec.prog x = IsaWitness.Forms.Impl.VectorResult.prog (VectorLogical.Orn.sites x) x.rd.toFin (VectorLogical.Orn.value x) := rfl

def ornV (v : Bank) (x : VectorLogical.Orn.Fields) : BitVec 128 :=
  let wide := VectorLogical.Orn.wide x
  let l := sliceV v (VectorLogical.Orn.srcN x) wide
  let r := sliceV v (VectorLogical.Orn.srcM x) wide
  (l ||| ~~~r).zeroExtend 128

theorem ornV_value (s : State) (x : VectorLogical.Orn.Fields) :
    (VectorLogical.Orn.value x s.regs).zeroExtend 128 = ornV (bank s) x := by
  simp [VectorLogical.Orn.value, maskValue, readSlice, ornV]

theorem ornV_high (v : Bank) (x : VectorLogical.Orn.Fields) (h : VectorLogical.Orn.wide x = false) :
    (ornV v x).extractLsb' 64 64 = 0 := by
  unfold ornV
  apply narrowBits
  rw [h]
  decide


-- In the model: VectorLogical/Data.lean:910, Table0.lean:71. Table inlines sizedExecSpec.

def notExec := IsaWitness.Forms.Impl.VectorResult.sizedExecSpec
  VectorLogical.Not.sites VectorLogical.Not.dst VectorLogical.Not.value VectorLogical.Not.value_reads

theorem not_cases :
    VectorLogical.Not.data.cases = IsaWitness.Forms.Impl.BtiStep.cases notExec VectorLogical.Not.form.seeIndex [] := rfl

theorem not_program (x : VectorLogical.Not.Fields) :
    notExec.prog x = IsaWitness.Forms.Impl.VectorResult.prog (VectorLogical.Not.sites x) x.rd.toFin (VectorLogical.Not.value x) := rfl

def notV (v : Bank) (x : VectorLogical.Not.Fields) : BitVec 128 :=
  let wide := VectorLogical.Not.wide x
  let l := sliceV v (VectorLogical.Not.src x) wide
  (~~~l).zeroExtend 128

theorem notV_value (s : State) (x : VectorLogical.Not.Fields) :
    (VectorLogical.Not.value x s.regs).zeroExtend 128 = notV (bank s) x := by
  simp [VectorLogical.Not.value, readSlice, notV]

theorem notV_high (v : Bank) (x : VectorLogical.Not.Fields) (h : VectorLogical.Not.wide x = false) :
    (notV v x).extractLsb' 64 64 = 0 := by
  unfold notV
  apply narrowBits
  rw [h]
  decide


-- In the model: VectorLogical/Data.lean:853, Table0.lean:55. Table inlines sizedExecSpec.

def bslExec := IsaWitness.Forms.Impl.VectorResult.sizedExecSpec
  VectorLogical.Bsl.sites VectorLogical.Bsl.dst VectorLogical.Bsl.value VectorLogical.Bsl.value_reads

theorem bsl_cases :
    VectorLogical.Bsl.data.cases = IsaWitness.Forms.Impl.BtiStep.cases bslExec VectorLogical.Bsl.form.seeIndex [4002] := rfl

theorem bsl_program (x : VectorLogical.Bsl.Fields) :
    bslExec.prog x = IsaWitness.Forms.Impl.VectorResult.prog (VectorLogical.Bsl.sites x) x.rd.toFin (VectorLogical.Bsl.value x) := rfl

def bslV (v : Bank) (x : VectorLogical.Bsl.Fields) : BitVec 128 :=
  let wide := VectorLogical.Bsl.wide x
  let l := sliceV v (VectorLogical.Bsl.srcN x) wide
  let r := sliceV v (VectorLogical.Bsl.srcM x) wide
  let d := sliceV v (VectorLogical.Bsl.dst x) wide
  (r ^^^ ((r ^^^ l) &&& d)).zeroExtend 128

theorem bslV_value (s : State) (x : VectorLogical.Bsl.Fields) :
    (VectorLogical.Bsl.value x s.regs).zeroExtend 128 = bslV (bank s) x := by
  simp [VectorLogical.Bsl.value, bitValue, readSlice, bslV]

theorem bslV_high (v : Bank) (x : VectorLogical.Bsl.Fields) (h : VectorLogical.Bsl.wide x = false) :
    (bslV v x).extractLsb' 64 64 = 0 := by
  unfold bslV
  apply narrowBits
  rw [h]
  decide


-- In the model: VectorLogical/Data.lean:845, Table0.lean:166. Table inlines sizedExecSpec.

def bitExec := IsaWitness.Forms.Impl.VectorResult.sizedExecSpec
  VectorLogical.Bit.sites VectorLogical.Bit.dst VectorLogical.Bit.value VectorLogical.Bit.value_reads

theorem bit_cases :
    VectorLogical.Bit.data.cases = IsaWitness.Forms.Impl.BtiStep.cases bitExec VectorLogical.Bit.form.seeIndex [4001] := rfl

theorem bit_program (x : VectorLogical.Bit.Fields) :
    bitExec.prog x = IsaWitness.Forms.Impl.VectorResult.prog (VectorLogical.Bit.sites x) x.rd.toFin (VectorLogical.Bit.value x) := rfl

def bitV (v : Bank) (x : VectorLogical.Bit.Fields) : BitVec 128 :=
  let wide := VectorLogical.Bit.wide x
  let l := sliceV v (VectorLogical.Bit.srcN x) wide
  let r := sliceV v (VectorLogical.Bit.srcM x) wide
  let d := sliceV v (VectorLogical.Bit.dst x) wide
  (d ^^^ ((d ^^^ l) &&& r)).zeroExtend 128

theorem bitV_value (s : State) (x : VectorLogical.Bit.Fields) :
    (VectorLogical.Bit.value x s.regs).zeroExtend 128 = bitV (bank s) x := by
  simp [VectorLogical.Bit.value, bitValue, readSlice, bitV]

theorem bitV_high (v : Bank) (x : VectorLogical.Bit.Fields) (h : VectorLogical.Bit.wide x = false) :
    (bitV v x).extractLsb' 64 64 = 0 := by
  unfold bitV
  apply narrowBits
  rw [h]
  decide


-- In the model: VectorLogical/Data.lean:837, Table0.lean:150. Table inlines sizedExecSpec.

def bifExec := IsaWitness.Forms.Impl.VectorResult.sizedExecSpec
  VectorLogical.Bif.sites VectorLogical.Bif.dst VectorLogical.Bif.value VectorLogical.Bif.value_reads

theorem bif_cases :
    VectorLogical.Bif.data.cases = IsaWitness.Forms.Impl.BtiStep.cases bifExec VectorLogical.Bif.form.seeIndex [4000] := rfl

theorem bif_program (x : VectorLogical.Bif.Fields) :
    bifExec.prog x = IsaWitness.Forms.Impl.VectorResult.prog (VectorLogical.Bif.sites x) x.rd.toFin (VectorLogical.Bif.value x) := rfl

def bifV (v : Bank) (x : VectorLogical.Bif.Fields) : BitVec 128 :=
  let wide := VectorLogical.Bif.wide x
  let l := sliceV v (VectorLogical.Bif.srcN x) wide
  let r := sliceV v (VectorLogical.Bif.srcM x) wide
  let d := sliceV v (VectorLogical.Bif.dst x) wide
  (d ^^^ ((d ^^^ l) &&& ~~~r)).zeroExtend 128

theorem bifV_value (s : State) (x : VectorLogical.Bif.Fields) :
    (VectorLogical.Bif.value x s.regs).zeroExtend 128 = bifV (bank s) x := by
  simp [VectorLogical.Bif.value, bitValue, readSlice, bifV]

theorem bifV_high (v : Bank) (x : VectorLogical.Bif.Fields) (h : VectorLogical.Bif.wide x = false) :
    (bifV v x).extractLsb' 64 64 = 0 := by
  unfold bifV
  apply narrowBits
  rw [h]
  decide


-- In the model: VectorLogical/Data.lean:1182, 1361–1431. Require the decoded operation as for MOVI.

def mvniV (_v : Bank) (x : Mvni.Fields) : BitVec 128 :=
  let wide := Mvni.wide x
  let bits := Imm.repeatImm wide (Mvni.immediate x)
  (~~~bits).zeroExtend 128

theorem mvni_program (x : Mvni.Fields) (h : Mvni.option x = some .ImmediateOp_MVNI) :
    Mvni.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog Imm.execSites x.rd.toFin (Mvni.value x) := by
  simp only [Mvni.exec, h, Option.isSome_some, ↓reduceIte]
  rfl

theorem mvniV_value (s : State) (x : Mvni.Fields) (h : Mvni.option x = some .ImmediateOp_MVNI) :
    (Mvni.value x s.regs).zeroExtend 128 = mvniV (bank s) x := by
  simp [Mvni.value, Mvni.kind, h, Imm.arithmetic, mvniV]

theorem mvniV_high (v : Bank) (x : Mvni.Fields) (h : Mvni.wide x = false) :
    (mvniV v x).extractLsb' 64 64 = 0 := by
  unfold mvniV
  apply narrowBits
  rw [h]
  decide


-- In the model: VectorLogical/Data.lean:1195, 1361–1431. Require the decoded operation as for MOVI.

def orrImmV (v : Bank) (x : OrrImm.Fields) : BitVec 128 :=
  let wide := OrrImm.wide x
  let bits := Imm.repeatImm wide (OrrImm.immediate x)
  (sliceV v (OrrImm.dst x) wide ||| bits).zeroExtend 128

theorem orrImm_program (x : OrrImm.Fields) (h : OrrImm.option x = some .ImmediateOp_ORR) :
    OrrImm.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog Imm.execSites x.rd.toFin (OrrImm.value x) := by
  simp only [OrrImm.exec, h, Option.isSome_some, ↓reduceIte]
  rfl

theorem orrImmV_value (s : State) (x : OrrImm.Fields) (h : OrrImm.option x = some .ImmediateOp_ORR) :
    (OrrImm.value x s.regs).zeroExtend 128 = orrImmV (bank s) x := by
  simp [OrrImm.value, OrrImm.kind, h, Imm.arithmetic, orrImmV, readSlice]

theorem orrImmV_high (v : Bank) (x : OrrImm.Fields) (h : OrrImm.wide x = false) :
    (orrImmV v x).extractLsb' 64 64 = 0 := by
  unfold orrImmV
  apply narrowBits
  rw [h]
  decide


-- In the model: VectorLogical/Data.lean:1025, 1361–1431. Require the decoded operation as for MOVI.

def bicImmV (v : Bank) (x : BicImm.Fields) : BitVec 128 :=
  let wide := BicImm.wide x
  let bits := Imm.repeatImm wide (BicImm.immediate x)
  (sliceV v (BicImm.dst x) wide &&& ~~~bits).zeroExtend 128

theorem bicImm_program (x : BicImm.Fields) (h : BicImm.option x = some .ImmediateOp_BIC) :
    BicImm.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog Imm.execSites x.rd.toFin (BicImm.value x) := by
  simp only [BicImm.exec, h, Option.isSome_some, ↓reduceIte]
  rfl

theorem bicImmV_value (s : State) (x : BicImm.Fields) (h : BicImm.option x = some .ImmediateOp_BIC) :
    (BicImm.value x s.regs).zeroExtend 128 = bicImmV (bank s) x := by
  simp [BicImm.value, BicImm.kind, h, Imm.arithmetic, bicImmV, readSlice]

theorem bicImmV_high (v : Bank) (x : BicImm.Fields) (h : BicImm.wide x = false) :
    (bicImmV v x).extractLsb' 64 64 = 0 := by
  unfold bicImmV
  apply narrowBits
  rw [h]
  decide


-- The classifier groups immediate operations by encoding. Use the selected
-- table entry for the execution sites and the mnemonic for the value.
def mvniFields (f : Mvni.Fields) : Movi.Unrestricted.Fields :=
  ⟨f.q, 1, f.a, f.b, f.c, f.mode_hi, f.mode_lo, f.d, f.e, f.f, f.g, f.h, f.rd⟩

def orrFields (f : OrrImm.Fields) : Movi.Unrestricted.Fields :=
  ⟨f.q, 0, f.a, f.b, f.c, f.mode_hi, 1, f.d, f.e, f.f, f.g, f.h, f.rd⟩

def mslFields (f : BicImm.Fields) : Mvni.Fields :=
  ⟨f.q, f.a, f.b, f.c, f.mode_hi, 1, f.d, f.e, f.f, f.g, f.h, f.rd⟩

theorem movi_selected (f : Movi.Fields) {k : ImmediateOp} (h : Movi.option f = some k) :
    Movi.exec.prog f = IsaWitness.Forms.Impl.VectorResult.prog Imm.execSites f.val.rd.toFin (Movi.value f) := by
  simp only [Movi.exec, h, Option.isSome_some, ↓reduceIte]
  rfl

theorem msl_program (f : BicImm.Fields) (h : BicImm.option f = some .ImmediateOp_MVNI) :
    BicImm.exec.prog f = IsaWitness.Forms.Impl.VectorResult.prog Imm.execSites f.rd.toFin (BicImm.value f) := by
  simp only [BicImm.exec, h, Option.isSome_some, ↓reduceIte]
  rfl

-- Within the active width every group of b bits can be read separately.
-- An immediate lane comes from the expanded operand before the operation.
private theorem bitsFit {q : Bool} {i b : Nat} (h : i * b + b ≤ dataSize q) :
    i * b + b ≤ 128 := by
  cases q <;> simp [dataSize] at h <;> omega

theorem eorV_lane (v : Bank) (x : VectorLogical.Eor.Fields) (i b : Nat)
    (fit : i * b + b ≤ dataSize (VectorLogical.Eor.wide x)) :
    (eorV v x).extractLsb' (i * b) b =
      (v (VectorLogical.Eor.srcM x)).extractLsb' (i * b) b ^^^ (v (VectorLogical.Eor.srcN x)).extractLsb' (i * b) b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have inWidth : i * b + j < dataSize (VectorLogical.Eor.wide x) := by omega
  have inReg : i * b + j < 128 := by have := bitsFit fit; omega
  simp [eorV, sliceV, hj, inWidth, inReg]

theorem andV_lane (v : Bank) (x : VectorLogical.And.Fields) (i b : Nat)
    (fit : i * b + b ≤ dataSize (VectorLogical.And.wide x)) :
    (andV v x).extractLsb' (i * b) b =
      (v (VectorLogical.And.srcN x)).extractLsb' (i * b) b &&& (v (VectorLogical.And.srcM x)).extractLsb' (i * b) b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have inWidth : i * b + j < dataSize (VectorLogical.And.wide x) := by omega
  have inReg : i * b + j < 128 := by have := bitsFit fit; omega
  simp [andV, sliceV, hj, inWidth, inReg]

theorem orrRegV_lane (v : Bank) (x : VectorLogical.OrrReg.Fields) (i b : Nat)
    (fit : i * b + b ≤ dataSize (VectorLogical.OrrReg.wide x)) :
    (orrRegV v x).extractLsb' (i * b) b =
      (v (VectorLogical.OrrReg.srcN x)).extractLsb' (i * b) b ||| (v (VectorLogical.OrrReg.srcM x)).extractLsb' (i * b) b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have inWidth : i * b + j < dataSize (VectorLogical.OrrReg.wide x) := by omega
  have inReg : i * b + j < 128 := by have := bitsFit fit; omega
  simp [orrRegV, sliceV, hj, inWidth, inReg]

theorem bicRegV_lane (v : Bank) (x : VectorLogical.BicReg.Fields) (i b : Nat)
    (fit : i * b + b ≤ dataSize (VectorLogical.BicReg.wide x)) :
    (bicRegV v x).extractLsb' (i * b) b =
      (v (VectorLogical.BicReg.srcN x)).extractLsb' (i * b) b &&& ~~~(v (VectorLogical.BicReg.srcM x)).extractLsb' (i * b) b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have inWidth : i * b + j < dataSize (VectorLogical.BicReg.wide x) := by omega
  have inReg : i * b + j < 128 := by have := bitsFit fit; omega
  simp [bicRegV, sliceV, hj, inWidth, inReg]

theorem ornV_lane (v : Bank) (x : VectorLogical.Orn.Fields) (i b : Nat)
    (fit : i * b + b ≤ dataSize (VectorLogical.Orn.wide x)) :
    (ornV v x).extractLsb' (i * b) b =
      (v (VectorLogical.Orn.srcN x)).extractLsb' (i * b) b ||| ~~~(v (VectorLogical.Orn.srcM x)).extractLsb' (i * b) b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have inWidth : i * b + j < dataSize (VectorLogical.Orn.wide x) := by omega
  have inReg : i * b + j < 128 := by have := bitsFit fit; omega
  simp [ornV, sliceV, hj, inWidth, inReg]

theorem notV_lane (v : Bank) (x : VectorLogical.Not.Fields) (i b : Nat)
    (fit : i * b + b ≤ dataSize (VectorLogical.Not.wide x)) :
    (notV v x).extractLsb' (i * b) b =
      ~~~(v (VectorLogical.Not.src x)).extractLsb' (i * b) b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have inWidth : i * b + j < dataSize (VectorLogical.Not.wide x) := by omega
  have inReg : i * b + j < 128 := by have := bitsFit fit; omega
  simp [notV, sliceV, hj, inWidth, inReg]

theorem bslV_lane (v : Bank) (x : VectorLogical.Bsl.Fields) (i b : Nat)
    (fit : i * b + b ≤ dataSize (VectorLogical.Bsl.wide x)) :
    (bslV v x).extractLsb' (i * b) b =
      (v (VectorLogical.Bsl.srcM x)).extractLsb' (i * b) b ^^^ (((v (VectorLogical.Bsl.srcM x)).extractLsb' (i * b) b ^^^ (v (VectorLogical.Bsl.srcN x)).extractLsb' (i * b) b) &&& (v (VectorLogical.Bsl.dst x)).extractLsb' (i * b) b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have inWidth : i * b + j < dataSize (VectorLogical.Bsl.wide x) := by omega
  have inReg : i * b + j < 128 := by have := bitsFit fit; omega
  simp [bslV, sliceV, hj, inWidth, inReg]

theorem bitV_lane (v : Bank) (x : VectorLogical.Bit.Fields) (i b : Nat)
    (fit : i * b + b ≤ dataSize (VectorLogical.Bit.wide x)) :
    (bitV v x).extractLsb' (i * b) b =
      (v (VectorLogical.Bit.dst x)).extractLsb' (i * b) b ^^^ (((v (VectorLogical.Bit.dst x)).extractLsb' (i * b) b ^^^ (v (VectorLogical.Bit.srcN x)).extractLsb' (i * b) b) &&& (v (VectorLogical.Bit.srcM x)).extractLsb' (i * b) b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have inWidth : i * b + j < dataSize (VectorLogical.Bit.wide x) := by omega
  have inReg : i * b + j < 128 := by have := bitsFit fit; omega
  simp [bitV, sliceV, hj, inWidth, inReg]

theorem bifV_lane (v : Bank) (x : VectorLogical.Bif.Fields) (i b : Nat)
    (fit : i * b + b ≤ dataSize (VectorLogical.Bif.wide x)) :
    (bifV v x).extractLsb' (i * b) b =
      (v (VectorLogical.Bif.dst x)).extractLsb' (i * b) b ^^^ (((v (VectorLogical.Bif.dst x)).extractLsb' (i * b) b ^^^ (v (VectorLogical.Bif.srcN x)).extractLsb' (i * b) b) &&& ~~~(v (VectorLogical.Bif.srcM x)).extractLsb' (i * b) b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have inWidth : i * b + j < dataSize (VectorLogical.Bif.wide x) := by omega
  have inReg : i * b + j < 128 := by have := bitsFit fit; omega
  simp [bifV, sliceV, hj, inWidth, inReg]

theorem mvniV_lane (v : Bank) (x : VectorLogical.Mvni.Fields) (i b : Nat)
    (fit : i * b + b ≤ dataSize (VectorLogical.Mvni.wide x)) :
    (mvniV v x).extractLsb' (i * b) b =
      ~~~(Imm.repeatImm (VectorLogical.Mvni.wide x) (VectorLogical.Mvni.immediate x)).extractLsb' (i * b) b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have inWidth : i * b + j < dataSize (VectorLogical.Mvni.wide x) := by omega
  have inReg : i * b + j < 128 := by have := bitsFit fit; omega
  simp [mvniV, hj, inWidth, inReg]

theorem orrImmV_lane (v : Bank) (x : VectorLogical.OrrImm.Fields) (i b : Nat)
    (fit : i * b + b ≤ dataSize (VectorLogical.OrrImm.wide x)) :
    (orrImmV v x).extractLsb' (i * b) b =
      (v (VectorLogical.OrrImm.dst x)).extractLsb' (i * b) b ||| (Imm.repeatImm (VectorLogical.OrrImm.wide x) (VectorLogical.OrrImm.immediate x)).extractLsb' (i * b) b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have inWidth : i * b + j < dataSize (VectorLogical.OrrImm.wide x) := by omega
  have inReg : i * b + j < 128 := by have := bitsFit fit; omega
  simp [orrImmV, sliceV, hj, inWidth, inReg]

theorem bicImmV_lane (v : Bank) (x : VectorLogical.BicImm.Fields) (i b : Nat)
    (fit : i * b + b ≤ dataSize (VectorLogical.BicImm.wide x)) :
    (bicImmV v x).extractLsb' (i * b) b =
      (v (VectorLogical.BicImm.dst x)).extractLsb' (i * b) b &&& ~~~(Imm.repeatImm (VectorLogical.BicImm.wide x) (VectorLogical.BicImm.immediate x)).extractLsb' (i * b) b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have inWidth : i * b + j < dataSize (VectorLogical.BicImm.wide x) := by omega
  have inReg : i * b + j < 128 := by have := bitsFit fit; omega
  simp [bicImmV, sliceV, hj, inWidth, inReg]

end IsaWitness.Release.Export.TwoRunSimdSteps
end
