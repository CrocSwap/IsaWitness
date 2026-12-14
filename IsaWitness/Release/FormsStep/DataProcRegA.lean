/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export
public import IsaWitness.ModelIface.Decode.Export.FormsStepDataProcRegA
public import IsaWitness.ModelIface.Core.Export.ModelFacts

/-!
# `Release.FormsStep.DataProcRegA`: `FormData.Step` for 20 `DataProcReg` Part A forms (D934 / D937)

Connects the 20 exported `step_*` theorems from `ModelIface.Decode.Export.FormsStepDataProcRegA`
to `FormData.Step` for `AddSubCarry` (4), `AddSubShift` (4), `AddSubExtend` (4), and
`LogicalShift` (8).
-/

set_option autoImplicit false
namespace IsaWitness.Release.FormsStep.DataProcRegA
open IsaWitness.Forms.Impl
open IsaWitness.Export.FormsStep.DataProcRegA
open IsaWitness.ModelIface.Decode.FormsStep.IntKit
open IsaWitness.ModelIface.Decode.FormsStep.DataProcRegA

private theorem bti_cases_split {F : Type} {spec : BtiStep.ExecSpec F}
    {see : Int} {occs : List Nat} {c : IsaWitness.Std.Case F}
    {r : IsaWitness.ModelIface.Model.Regs}
    (hc : c ∈ BtiStep.cases spec see occs) (hctx : c.ctx.Holds r) :
    (c = EodCases.caseB (fun b x => EodCases.eodW b (spec.prog x)) see occs false ∧
      IsaWitness.Std.featureAt r .FEAT_BTI = false) ∨
    (c = EodCases.caseB (fun b x => EodCases.eodW b (spec.prog x)) see occs true ∧
      IsaWitness.Std.featureAt r .FEAT_BTI = true) := by
  rcases List.mem_cons.1 hc with rfl | hc
  · left; exact ⟨rfl, by simpa [IsaWitness.Std.Atom.holds] using hctx _ (List.Mem.head _)⟩
  rcases List.mem_cons.1 hc with rfl | hc
  · right; exact ⟨rfl, by simpa [IsaWitness.Std.Atom.holds] using hctx _ (List.Mem.head _)⟩
  cases hc

/-! ## Pure definitional bridges between `FormsStep.DataProcRegA` and `Forms.Impl` -/

private theorem rd32_eq (n : BitVec 5) (r : IsaWitness.ModelIface.Model.Regs) :
    rd32 n r = Forms.AddSubShift.rd32 n r := by
  unfold rd32 rd64 Forms.AddSubShift.rd32
  by_cases h : n.toNat = 31
  · simp [h]
  · simp only [h, ↓reduceIte, BitVec.extractLsb, BitVec.extractLsb', Nat.shiftRight_zero]; rfl

private theorem op64_eq (Rn : BitVec 5) (r : IsaWitness.ModelIface.Model.Regs) :
    (if Rn.toNat = 31 then r.SP_EL0 else r.gpr[Rn.toNat]?.getD 0) =
      Forms.AddSubImm.op64 Rn r := by
  unfold Forms.AddSubImm.op64
  by_cases h : Rn.toNat < 31
  · have hne : Rn.toNat ≠ 31 := by omega
    simp [h, hne]
  · have he : Rn.toNat = 31 := by have := Rn.isLt; omega
    simp [he]

private theorem writeX64_eq (Rd : BitVec 5) (v : BitVec 64)
    (r : IsaWitness.ModelIface.Model.Regs) :
    writeX64 Rd v r = Forms.AddSubShift.writeX64 Rd v r := by
  unfold writeX64 Forms.AddSubShift.writeX64
  by_cases h : Rd.toNat < 31
  · have hne : Rd.toNat ≠ 31 := by omega
    simp only [h, hne, ↓reduceIte, ↓reduceDIte, Vector.setIfInBounds, Vector.set,
      Array.setIfInBounds, Vector.size_toArray]
  · have he : Rd.toNat = 31 := by have := Rd.isLt; omega
    simp [he]

private theorem writeDst_eq (S : Bool) (Rd : BitVec 5) (v : BitVec 64)
    (r : IsaWitness.ModelIface.Model.Regs) :
    writeDst S Rd v r = Forms.AddSubImm.writeDst S Rd v r := by
  unfold writeDst writeX64 Forms.AddSubImm.writeDst
  by_cases h : Rd.toNat < 31
  · have hne : Rd.toNat ≠ 31 := by omega
    simp only [h, hne, false_and, ↓reduceIte, ↓reduceDIte]
    refine congrArg (fun g => { r with gpr := g }) ?_
    simp only [Vector.setIfInBounds, Vector.set, Array.setIfInBounds, Vector.size_toArray, h,
      ↓reduceDIte]
  · have he : Rd.toNat = 31 := by have := Rd.isLt; omega
    cases S <;> simp [he]

private theorem addSubCarryProg_eq (S op : Bool) (sf : BitVec 1) (Rd Rn Rm : BitVec 5) :
    addSubCarryProg S op sf Rd Rn Rm
      (Forms.AddSubCarry.footprint S { wide := sf == 1#1, Rd := Rd, Rn := Rn, Rm := Rm }) =
    Forms.AddSubCarry.execProg S op { wide := sf == 1#1, Rd := Rd, Rn := Rn, Rm := Rm } := by
  unfold addSubCarryProg Forms.AddSubCarry.execProg Forms.AddSubCarry.drawSites
  refine congrArg (fun f => BtiStep.bumps [3913, 3914] (IsaWitness.Std.Prog.setRegs f _ .done)) ?_
  funext _ r
  unfold addSubCarryWrite addSubCarryResult Forms.AddSubCarry.writeResult Forms.AddSubCarry.result
    Forms.AddSubImm.opnd2
  rw [rd32_eq Rn r, rd32_eq Rm r]
  rcases bv1_cases sf with rfl | rfl <;> exact writeX64_eq Rd _ _

private theorem shiftVal_eq_shiftV {w : Nat} (sh : BitVec 2) (hsh : sh ≠ 3#2)
    (v : BitVec w) (amt : Nat) :
    shiftVal (decShift sh) v amt =
      Forms.AddSubShift.shiftV (Forms.AddSubShift.decShift sh) v amt := by
  have : sh = 0#2 ∨ sh = 1#2 ∨ sh = 2#2 ∨ sh = 3#2 := by revert sh; decide
  rcases this with rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · rfl
  · exact absurd rfl hsh

private theorem addSubShiftProg_eq (S op : Bool) (x : Forms.AddSubShift.Fields) :
    addSubShiftProg S op x.sf x.shift x.Rm x.imm6 x.Rn x.Rd
      (Forms.AddSubShift.resultFootprint S x) =
    Forms.AddSubShift.execProg S op x := by
  unfold addSubShiftProg Forms.AddSubShift.execProg
  change (if Forms.AddSubShift.bad x = true then _ else _) = _
  by_cases hb : Forms.AddSubShift.bad x = true
  · simp [hb]
  · simp only [hb, ↓reduceIte]
    have hsh : x.shift ≠ 3#2 := by
      intro h3; apply hb; simp [Forms.AddSubShift.bad, h3]
    refine congrArg (fun f => IsaWitness.Std.Prog.bump 3918 (IsaWitness.Std.Prog.bump 3919
        (IsaWitness.Std.Prog.bump 3920 (IsaWitness.Std.Prog.setRegs f _ .done)))) ?_
    funext _ r
    unfold addSubShiftWrite addSubShiftResult Forms.AddSubShift.writeResult
      Forms.AddSubShift.result Forms.AddSubImm.opnd2 Forms.AddSubImm.cin
    rw [rd32_eq x.Rn r, rd32_eq x.Rm r, shiftVal_eq_shiftV x.shift hsh,
      shiftVal_eq_shiftV x.shift hsh]
    exact writeX64_eq x.Rd _ _

private theorem decExtend_eq (opt : BitVec 3) :
    decExtend opt = Forms.AddSubExtend.kind opt := by
  have : opt = 0#3 ∨ opt = 1#3 ∨ opt = 2#3 ∨ opt = 3#3 ∨
      opt = 4#3 ∨ opt = 5#3 ∨ opt = 6#3 ∨ opt = 7#3 := by revert opt; decide
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem extRegVal_eq {w : Nat} (ext : IsaWitness.ModelIface.Model.ExtendType) (amt : Nat)
    (v : BitVec w) :
    extRegVal ext amt v = Forms.AddSubExtend.regValue ext amt v := by
  cases ext <;> rfl

private theorem addSubExtProg_eq (S op : Bool) (sf : BitVec 1) (Rm : BitVec 5)
    (opt imm3 : BitVec 3) (Rn Rd : BitVec 5) :
    addSubExtProg S op sf Rm opt imm3 Rn Rd
      (Forms.AddSubExtend.footprint S
        { wide := sf == 1#1, Rd := Rd, Rn := Rn, Rm := Rm, option := opt, shift := imm3 }) =
    Forms.AddSubExtend.execProg S op
      { wide := sf == 1#1, Rd := Rd, Rn := Rn, Rm := Rm, option := opt, shift := imm3 } := by
  unfold addSubExtProg Forms.AddSubExtend.execProg Forms.AddSubExtend.bad Forms.AddSubExtend.sites
  by_cases hb : ((↑imm3.toNat : Int) >b 4) = true
  · simp [hb]
  · simp only [hb, ↓reduceIte]
    refine congrArg (fun f => BtiStep.bumps [3928, 2457, 2458, 3929, 3930]
        (IsaWitness.Std.Prog.setRegs f _ .done)) ?_
    funext _ r
    unfold addSubExtWrite addSubExtResult Forms.AddSubExtend.writeResult
      Forms.AddSubExtend.result Forms.AddSubImm.op32 Forms.AddSubImm.opnd2 Forms.AddSubImm.cin
    rw [op64_eq Rn r, rd32_eq Rm r, decExtend_eq opt, extRegVal_eq, extRegVal_eq]
    rcases bv1_cases sf with rfl | rfl <;> exact writeDst_eq S Rd _ _

private theorem shiftVal_eq_varShift {w : Nat} (sh : BitVec 2) (v : BitVec w) (amt : Nat) :
    shiftVal (decShift sh) v amt =
      Forms.VariableShift.shift (Forms.AddSubShift.decShift sh) v amt := by
  have : sh = 0#2 ∨ sh = 1#2 ∨ sh = 2#2 ∨ sh = 3#2 := by revert sh; decide
  rcases this with rfl | rfl | rfl | rfl <;> rfl

private theorem logShiftProg_eq (op : IsaWitness.ModelIface.Model.LogicalOp) (inv S : Bool)
    (sf : BitVec 1) (shift : BitVec 2) (Rm : BitVec 5) (imm6 : BitVec 6) (Rn Rd : BitVec 5) :
    logShiftProg op inv S sf shift Rm imm6 Rn Rd
      (Forms.LogicalShift.footprint S
        { sf := sf, Rd := Rd, Rn := Rn, Rm := Rm, shift := shift, imm6 := imm6 }) =
    Forms.LogicalShift.execProg op inv S
      { sf := sf, Rd := Rd, Rn := Rn, Rm := Rm, shift := shift, imm6 := imm6 } := by
  unfold logShiftProg Forms.LogicalShift.execProg Forms.LogicalShift.bad Forms.LogicalShift.sites
  by_cases hb : (sf == 0#1 && imm6.getLsbD 5) = true
  · simp only [hb, ↓reduceIte]
  · simp only [hb, ↓reduceIte]
    refine congrArg (fun f => BtiStep.bumps [3957] (IsaWitness.Std.Prog.setRegs f _ .done)) ?_
    funext _ r
    unfold logShiftWrite logShiftResult logShiftApply logShiftFlags
      Forms.LogicalShift.writeResult Forms.LogicalShift.result Forms.LogicalShift.value
      Forms.LogicalImm.applyOp Forms.LogicalImm.flags Forms.AddSubImm.opnd2
    rw [rd32_eq Rn r, rd32_eq Rm r, shiftVal_eq_varShift, shiftVal_eq_varShift]
    rcases bv1_cases sf with rfl | rfl <;> exact writeX64_eq Rd _ _

/-! ## `FormData.Step` for all 20 `DataProcReg` Part A forms -/

public theorem step_adc_data : Forms.AddSubCarry.Adc.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases bti_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_adc x.sf x.Rm x.Rn x.Rd
      (Forms.AddSubCarry.footprint false (Forms.AddSubCarry.Adc.operands x)) pc s _
      ready hb (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
    dsimp only [Forms.AddSubCarry.Adc.operands] at h; rw [addSubCarryProg_eq] at h; exact h)

public theorem step_adcs_data : Forms.AddSubCarry.Adcs.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases bti_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_adcs x.sf x.Rm x.Rn x.Rd
      (Forms.AddSubCarry.footprint true (Forms.AddSubCarry.Adcs.operands x)) pc s _
      ready hb (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
    dsimp only [Forms.AddSubCarry.Adcs.operands] at h; rw [addSubCarryProg_eq] at h; exact h)

public theorem step_sbc_data : Forms.AddSubCarry.Sbc.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases bti_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_sbc x.sf x.Rm x.Rn x.Rd
      (Forms.AddSubCarry.footprint false (Forms.AddSubCarry.Sbc.operands x)) pc s _
      ready hb (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
    dsimp only [Forms.AddSubCarry.Sbc.operands] at h; rw [addSubCarryProg_eq] at h; exact h)

public theorem step_sbcs_data : Forms.AddSubCarry.Sbcs.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases bti_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_sbcs x.sf x.Rm x.Rn x.Rd
      (Forms.AddSubCarry.footprint true (Forms.AddSubCarry.Sbcs.operands x)) pc s _
      ready hb (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
    dsimp only [Forms.AddSubCarry.Sbcs.operands] at h; rw [addSubCarryProg_eq] at h; exact h)

public theorem step_add_shift_data : Forms.AddSubShift.Add.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases bti_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_add_shift x.sf x.shift x.Rm x.imm6 x.Rn x.Rd
      (Forms.AddSubShift.resultFootprint false x) pc s _
      ready hb (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
    rw [addSubShiftProg_eq _ _ x] at h; exact h)

public theorem step_adds_shift_data : Forms.AddSubShift.Adds.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases bti_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_adds_shift x.sf x.shift x.Rm x.imm6 x.Rn x.Rd
      (Forms.AddSubShift.resultFootprint true x) pc s _
      ready hb (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
    rw [addSubShiftProg_eq _ _ x] at h; exact h)

public theorem step_sub_shift_data : Forms.AddSubShift.Sub.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases bti_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_sub_shift x.sf x.shift x.Rm x.imm6 x.Rn x.Rd
      (Forms.AddSubShift.resultFootprint false x) pc s _
      ready hb (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
    rw [addSubShiftProg_eq _ _ x] at h; exact h)

public theorem step_subs_shift_data : Forms.AddSubShift.Subs.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases bti_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_subs_shift x.sf x.shift x.Rm x.imm6 x.Rn x.Rd
      (Forms.AddSubShift.resultFootprint true x) pc s _
      ready hb (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
    rw [addSubShiftProg_eq _ _ x] at h; exact h)

public theorem step_add_ext_data : Forms.AddSubExtend.Add.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases bti_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_add_ext x.sf x.Rm x.opt x.imm3 x.Rn x.Rd
      (Forms.AddSubExtend.footprint false (Forms.AddSubExtend.Add.operands x)) pc s _
      ready hb (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
    dsimp only [Forms.AddSubExtend.Add.operands] at h; rw [addSubExtProg_eq] at h; exact h)

public theorem step_adds_ext_data : Forms.AddSubExtend.Adds.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases bti_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_adds_ext x.sf x.Rm x.opt x.imm3 x.Rn x.Rd
      (Forms.AddSubExtend.footprint true (Forms.AddSubExtend.Adds.operands x)) pc s _
      ready hb (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
    dsimp only [Forms.AddSubExtend.Adds.operands] at h; rw [addSubExtProg_eq] at h; exact h)

public theorem step_sub_ext_data : Forms.AddSubExtend.Sub.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases bti_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_sub_ext x.sf x.Rm x.opt x.imm3 x.Rn x.Rd
      (Forms.AddSubExtend.footprint false (Forms.AddSubExtend.Sub.operands x)) pc s _
      ready hb (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
    dsimp only [Forms.AddSubExtend.Sub.operands] at h; rw [addSubExtProg_eq] at h; exact h)

public theorem step_subs_ext_data : Forms.AddSubExtend.Subs.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases bti_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_subs_ext x.sf x.Rm x.opt x.imm3 x.Rn x.Rd
      (Forms.AddSubExtend.footprint true (Forms.AddSubExtend.Subs.operands x)) pc s _
      ready hb (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
    dsimp only [Forms.AddSubExtend.Subs.operands] at h; rw [addSubExtProg_eq] at h; exact h)

public theorem step_and_shift_data : Forms.LogicalShift.And.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases bti_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_and_shift x.sf x.shift x.Rm x.imm6 x.Rn x.Rd
      (Forms.LogicalShift.footprint false (Forms.LogicalShift.And.operands x)) pc s _
      ready hb (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
    dsimp only [Forms.LogicalShift.And.operands] at h; rw [logShiftProg_eq] at h; exact h)

public theorem step_ands_shift_data : Forms.LogicalShift.Ands.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases bti_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_ands_shift x.sf x.shift x.Rm x.imm6 x.Rn x.Rd
      (Forms.LogicalShift.footprint true (Forms.LogicalShift.Ands.operands x)) pc s _
      ready hb (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
    dsimp only [Forms.LogicalShift.Ands.operands] at h; rw [logShiftProg_eq] at h; exact h)

public theorem step_bic_shift_data : Forms.LogicalShift.Bic.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases bti_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_bic_shift x.sf x.shift x.Rm x.imm6 x.Rn x.Rd
      (Forms.LogicalShift.footprint false (Forms.LogicalShift.Bic.operands x)) pc s _
      ready hb (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
    dsimp only [Forms.LogicalShift.Bic.operands] at h; rw [logShiftProg_eq] at h; exact h)

public theorem step_bics_shift_data : Forms.LogicalShift.Bics.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases bti_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_bics_shift x.sf x.shift x.Rm x.imm6 x.Rn x.Rd
      (Forms.LogicalShift.footprint true (Forms.LogicalShift.Bics.operands x)) pc s _
      ready hb (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
    dsimp only [Forms.LogicalShift.Bics.operands] at h; rw [logShiftProg_eq] at h; exact h)

public theorem step_eon_shift_data : Forms.LogicalShift.Eon.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases bti_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_eon_shift x.sf x.shift x.Rm x.imm6 x.Rn x.Rd
      (Forms.LogicalShift.footprint false (Forms.LogicalShift.Eon.operands x)) pc s _
      ready hb (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
    dsimp only [Forms.LogicalShift.Eon.operands] at h; rw [logShiftProg_eq] at h; exact h)

public theorem step_eor_shift_data : Forms.LogicalShift.Eor.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases bti_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_eor_shift x.sf x.shift x.Rm x.imm6 x.Rn x.Rd
      (Forms.LogicalShift.footprint false (Forms.LogicalShift.Eor.operands x)) pc s _
      ready hb (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
    dsimp only [Forms.LogicalShift.Eor.operands] at h; rw [logShiftProg_eq] at h; exact h)

public theorem step_orn_shift_data : Forms.LogicalShift.Orn.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases bti_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_orn_shift x.sf x.shift x.Rm x.imm6 x.Rn x.Rd
      (Forms.LogicalShift.footprint false (Forms.LogicalShift.Orn.operands x)) pc s _
      ready hb (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
    dsimp only [Forms.LogicalShift.Orn.operands] at h; rw [logShiftProg_eq] at h; exact h)

public theorem step_orr_shift_data : Forms.LogicalShift.Orr.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases bti_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_orr_shift x.sf x.shift x.Rm x.imm6 x.Rn x.Rd
      (Forms.LogicalShift.footprint false (Forms.LogicalShift.Orr.operands x)) pc s _
      ready hb (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
    dsimp only [Forms.LogicalShift.Orr.operands] at h; rw [logShiftProg_eq] at h; exact h)

end IsaWitness.Release.FormsStep.DataProcRegA
