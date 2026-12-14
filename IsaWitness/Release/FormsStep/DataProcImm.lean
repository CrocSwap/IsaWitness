/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export
public import IsaWitness.ModelIface.Decode.Export.FormsStepDataProcImm
public import IsaWitness.ModelIface.Core.Export.ModelFacts

/-!
# `Release.FormsStep.DataProcImm`: `FormData.Step` for all 17 `DataProcImm` forms (D934 / D937)

Connects the 17 exported `step_*` theorems from `ModelIface.Decode.Export.FormsStepDataProcImm`
to `FormData.Step` for `AddSubImm` (4), `AddressRelative` (2), `MoveWide` (3), `Extract` (1),
`LogicalImm` (4), and `Bitfield` (3).
-/

set_option autoImplicit false
namespace IsaWitness.Release.FormsStep.DataProcImm
open IsaWitness.Forms.Impl
open IsaWitness.Export.FormsStep.DataProcImm
open IsaWitness.ModelIface.Decode.FormsStep.IntKit
open IsaWitness.ModelIface.Decode.FormsStep.DataProcImm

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

private theorem guarded_bti_cases_split {F : Type} {spec : BtiStep.ExecSpec F}
    {rejects : F → Bool} {see : Int} {occs : List Nat} {c : IsaWitness.Std.Case F}
    {r : IsaWitness.ModelIface.Model.Regs}
    (hc : c ∈ GuardedBtiStep.cases spec rejects see occs) (hctx : c.ctx.Holds r) :
    (c = GuardedBtiStep.formCase spec rejects see occs false ∧
      IsaWitness.Std.featureAt r .FEAT_BTI = false) ∨
    (c = GuardedBtiStep.formCase spec rejects see occs true ∧
      IsaWitness.Std.featureAt r .FEAT_BTI = true) := by
  rcases List.mem_cons.1 hc with rfl | hc
  · left; exact ⟨rfl, by simpa [IsaWitness.Std.Atom.holds] using hctx _ (List.Mem.head _)⟩
  rcases List.mem_cons.1 hc with rfl | hc
  · right; exact ⟨rfl, by simpa [IsaWitness.Std.Atom.holds] using hctx _ (List.Mem.head _)⟩
  cases hc

/-! ## Pure definitional bridges between `FormsStep` and `Forms.Impl` -/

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

private theorem addSubImmWrite_eq (S op : Bool) (x : Forms.AddSubImm.Fields)
    (r : IsaWitness.ModelIface.Model.Regs) :
    addSubImmWrite S op x.sf x.Rd x.Rn x.imm12 x.sh r = Forms.AddSubImm.writeResult S op x r := by
  unfold addSubImmWrite addSubImmResult Forms.AddSubImm.writeResult Forms.AddSubImm.result
    Forms.AddSubImm.op32 Forms.AddSubImm.immOf Forms.AddSubImm.immOf32 Forms.AddSubImm.opnd2
    Forms.AddSubImm.cin
  rw [op64_eq]
  dsimp only
  exact writeDst_eq S x.Rd _ _

private theorem addSubImmProg_eq (S op : Bool) (x : Forms.AddSubImm.Fields) :
    addSubImmProg S op x.sf x.Rd x.Rn x.imm12 x.sh (Forms.AddSubImm.resultFootprint S x) =
      Forms.AddSubImm.execProg S op x := by
  unfold addSubImmProg Forms.AddSubImm.execProg
  congr 4; funext _ r; exact addSubImmWrite_eq S op x r

private theorem moveWideProg_eq (op : IsaWitness.ModelIface.Model.MoveWideOp)
    (x : Forms.MoveWide.Fields) :
    moveWideProg op x.sf x.hw x.imm x.Rd (Forms.MoveWide.footprint x) =
      Forms.MoveWide.execProg op x := by
  unfold moveWideProg Forms.MoveWide.execProg Forms.MoveWide.bad
  split
  · rfl
  · congr 2; funext _ r
    unfold moveWideWrite Forms.MoveWide.writeResult Forms.MoveWide.result
    simp only [rd32_eq]; rfl

private theorem extrResult_eq (x : Forms.Extract.Extr.Fields)
    (r : IsaWitness.ModelIface.Model.Regs) :
    extrResult x.sf x.imms x.Rn x.Rm r =
      Forms.Extract.result (Forms.Extract.Extr.operands x) r := by
  unfold extrResult Forms.Extract.result Forms.Extract.wide Forms.Extract.Extr.operands
  simp only [rd32_eq]; rfl

private theorem extrProg_eq (x : Forms.Extract.Extr.Fields) :
    extrProg x.sf x.N x.imms x.Rd x.Rn x.Rm (GprResult.footprint x.Rd) =
      Forms.Extract.execProg (Forms.Extract.Extr.operands x) := by
  unfold extrProg Forms.Extract.execProg Forms.Extract.bad Forms.Extract.Extr.operands
    GprResult.prog BtiStep.bumps
  split
  · rfl
  · have hfn :
        (fun (_ : IsaWitness.Std.State) r =>
          writeX64 x.Rd (extrResult x.sf x.imms x.Rn x.Rm r) r) =
        (fun _ r =>
          Forms.AddSubShift.writeX64 x.Rd
            (Forms.Extract.result (Forms.Extract.Extr.operands x) r) r) := by
      funext _ r; rw [extrResult_eq]; rfl
    exact congrArg (fun f => IsaWitness.Std.Prog.setRegs f (GprResult.footprint x.Rd) .done) hfn

private theorem logOperand_eq (n : Nat) (src : BitVec 5) (r : IsaWitness.ModelIface.Model.Regs) :
    logOperand n src r = Forms.LogicalImm.operand n src r := by
  unfold logOperand Forms.LogicalImm.operand
  split
  · rfl
  · rw [rd32_eq]

private theorem logImmProg_eq (op : IsaWitness.ModelIface.Model.LogicalOp) (setFlags : Bool)
    (x : Forms.MaskImmediate.Fields) :
    logImmProg op setFlags x.sf x.N x.immr x.imms x.Rn x.Rd
        (Forms.LogicalImm.resultFootprint setFlags x.Rd) =
      Forms.LogicalImm.execProg op setFlags x := by
  unfold logImmProg Forms.LogicalImm.execProg Forms.LogicalImm.wrongWidth Forms.LogicalImm.masks
    Forms.LogicalImm.width
  split
  · rfl
  · cases IsaWitness.ModelIface.Decode.BitMasks.masks x.N x.imms x.immr true
        (if x.sf = 1#1 then 64 else 32) with
    | none => rfl
    | some val =>
      rcases val with ⟨wmask, tmask⟩; dsimp only
      congr 2; funext _ r
      unfold logResultRegs Forms.LogicalImm.resultRegs
      rw [logOperand_eq, writeDst_eq]
      rfl

private theorem bfProg_eq (extend inzero : Bool) (x : Forms.MaskImmediate.Fields) :
    bfProg extend inzero x.sf x.N x.immr x.imms x.Rn x.Rd (Forms.Bitfield.footprint x) =
      Forms.Bitfield.execProg extend inzero x := by
  unfold bfProg Forms.Bitfield.execProg Forms.Bitfield.masks Forms.LogicalImm.width
  change (if Forms.Bitfield.wrongFields x = true then _ else _) = _
  split
  · rfl
  · cases IsaWitness.ModelIface.Decode.BitMasks.masks x.N x.imms x.immr false
        (if x.sf = 1#1 then 64 else 32) with
    | none => rfl
    | some val =>
      rcases val with ⟨wmask, tmask⟩; dsimp only
      congr 1; funext _ r
      unfold bfWriteResult Forms.Bitfield.writeResult
      rw [logOperand_eq, logOperand_eq]
      rfl

private theorem logImmGuarded_eq (op : IsaWitness.ModelIface.Model.LogicalOp) (setFlags : Bool)
    (b : Bool) (x : Forms.MaskImmediate.Fields) :
    (if logImmRejects x.sf x.N x.immr x.imms = true then
       logImmProg op setFlags x.sf x.N x.immr x.imms x.Rn x.Rd
         (Forms.LogicalImm.resultFootprint setFlags x.Rd)
     else IsaWitness.Std.EodCases.eodW b
       (logImmProg op setFlags x.sf x.N x.immr x.imms x.Rn x.Rd
         (Forms.LogicalImm.resultFootprint setFlags x.Rd))) =
    (if Forms.LogicalImm.rejectsBeforeBti x = true then GuardedBtiStep.undef
     else GuardedBtiStep.afterDecode (Forms.LogicalImm.execSpec op setFlags) b x) := by
  rw [logImmProg_eq]
  change (if Forms.LogicalImm.rejectsBeforeBti x = true then Forms.LogicalImm.execProg op setFlags x
    else GuardedBtiStep.afterDecode (Forms.LogicalImm.execSpec op setFlags) b x) = _
  split
  · rename_i hr
    unfold Forms.LogicalImm.rejectsBeforeBti at hr
    unfold Forms.LogicalImm.execProg GuardedBtiStep.undef
    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hr
    simp only [hr.1, hr.2, Bool.false_eq_true, ↓reduceIte]
  · rfl

private theorem bfGuarded_eq (extend inzero : Bool) (b : Bool) (x : Forms.MaskImmediate.Fields) :
    (if bfRejects x.sf x.N x.immr x.imms = true then
       bfProg extend inzero x.sf x.N x.immr x.imms x.Rn x.Rd (Forms.Bitfield.footprint x)
     else IsaWitness.Std.EodCases.eodW b
       (bfProg extend inzero x.sf x.N x.immr x.imms x.Rn x.Rd (Forms.Bitfield.footprint x))) =
    (if Forms.Bitfield.rejectsBeforeBti x = true then GuardedBtiStep.undef
     else GuardedBtiStep.afterDecode (Forms.Bitfield.execSpec extend inzero) b x) := by
  rw [bfProg_eq]
  change (if Forms.Bitfield.rejectsBeforeBti x = true then Forms.Bitfield.execProg extend inzero x
    else GuardedBtiStep.afterDecode (Forms.Bitfield.execSpec extend inzero) b x) = _
  split
  · rename_i hr
    unfold Forms.Bitfield.rejectsBeforeBti at hr
    unfold Forms.Bitfield.execProg GuardedBtiStep.undef
    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hr
    simp only [hr.1, hr.2, Bool.false_eq_true, ↓reduceIte]
  · rfl

/-! ## `FormData.Step` for all 17 `DataProcImm` forms -/

public theorem step_add_data : Forms.AddSubImm.Add.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases bti_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_add x.sf x.sh x.imm12 x.Rn x.Rd (Forms.AddSubImm.resultFootprint false x) pc s _
      ready hb (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
    rw [addSubImmProg_eq _ _ x] at h; exact h)

public theorem step_adds_data : Forms.AddSubImm.Adds.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases bti_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_adds x.sf x.sh x.imm12 x.Rn x.Rd (Forms.AddSubImm.resultFootprint true x) pc s _
      ready hb (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
    rw [addSubImmProg_eq _ _ x] at h; exact h)

public theorem step_sub_data : Forms.AddSubImm.Sub.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases bti_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_sub x.sf x.sh x.imm12 x.Rn x.Rd (Forms.AddSubImm.resultFootprint false x) pc s _
      ready hb (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
    rw [addSubImmProg_eq _ _ x] at h; exact h)

public theorem step_subs_data : Forms.AddSubImm.Subs.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases bti_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_subs x.sf x.sh x.imm12 x.Rn x.Rd (Forms.AddSubImm.resultFootprint true x) pc s _
      ready hb (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
    rw [addSubImmProg_eq _ _ x] at h; exact h)

public theorem step_adr_data : Forms.AddressRelative.Adr.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases bti_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;>
    exact step_adr x.immlo x.immhi x.Rd (GprResult.footprint x.Rd) pc s _
      ready hb (IsaWitness.Forms.Export.encode_mask _ _ rfl x)

public theorem step_adrp_data : Forms.AddressRelative.Adrp.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases bti_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;>
    exact step_adrp x.immlo x.immhi x.Rd (GprResult.footprint x.Rd) pc s _
      ready hb (IsaWitness.Forms.Export.encode_mask _ _ rfl x)

public theorem step_movk_data : Forms.MoveWide.Movk.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases bti_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_movk x.sf x.hw x.imm x.Rd (Forms.MoveWide.footprint x) pc s _
      ready hb (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
    rw [moveWideProg_eq _ x] at h; exact h)

public theorem step_movn_data : Forms.MoveWide.Movn.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases bti_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_movn x.sf x.hw x.imm x.Rd (Forms.MoveWide.footprint x) pc s _
      ready hb (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
    rw [moveWideProg_eq _ x] at h; exact h)

public theorem step_movz_data : Forms.MoveWide.Movz.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases bti_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_movz x.sf x.hw x.imm x.Rd (Forms.MoveWide.footprint x) pc s _
      ready hb (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
    rw [moveWideProg_eq _ x] at h; exact h)

public theorem step_extr_data : Forms.Extract.Extr.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases bti_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_extr x.sf x.N x.Rm x.imms x.Rn x.Rd (GprResult.footprint x.Rd) pc s _
      ready hb (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
    rw [extrProg_eq x] at h; exact h)

public theorem step_and_imm_data : Forms.LogicalImm.And.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases guarded_bti_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_and_imm x.sf x.N x.immr x.imms x.Rn x.Rd
      (Forms.LogicalImm.resultFootprint false x.Rd) pc s _
      ready hb (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
    rw [logImmGuarded_eq _ _ _ x] at h; exact h)

public theorem step_ands_imm_data : Forms.LogicalImm.Ands.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases guarded_bti_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_ands_imm x.sf x.N x.immr x.imms x.Rn x.Rd
      (Forms.LogicalImm.resultFootprint true x.Rd) pc s _
      ready hb (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
    rw [logImmGuarded_eq _ _ _ x] at h; exact h)

public theorem step_eor_imm_data : Forms.LogicalImm.Eor.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases guarded_bti_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_eor_imm x.sf x.N x.immr x.imms x.Rn x.Rd
      (Forms.LogicalImm.resultFootprint false x.Rd) pc s _
      ready hb (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
    rw [logImmGuarded_eq _ _ _ x] at h; exact h)

public theorem step_orr_imm_data : Forms.LogicalImm.Orr.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases guarded_bti_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_orr_imm x.sf x.N x.immr x.imms x.Rn x.Rd
      (Forms.LogicalImm.resultFootprint false x.Rd) pc s _
      ready hb (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
    rw [logImmGuarded_eq _ _ _ x] at h; exact h)

public theorem step_bfm_data : Forms.Bitfield.Bfm.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases guarded_bti_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_bfm x.sf x.N x.immr x.imms x.Rn x.Rd (Forms.Bitfield.footprint x) pc s _
      ready hb (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
    rw [bfGuarded_eq _ _ _ x] at h; exact h)

public theorem step_sbfm_data : Forms.Bitfield.Sbfm.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases guarded_bti_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_sbfm x.sf x.N x.immr x.imms x.Rn x.Rd (Forms.Bitfield.footprint x) pc s _
      ready hb (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
    rw [bfGuarded_eq _ _ _ x] at h; exact h)

public theorem step_ubfm_data : Forms.Bitfield.Ubfm.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases guarded_bti_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_ubfm x.sf x.N x.immr x.imms x.Rn x.Rd (Forms.Bitfield.footprint x) pc s _
      ready hb (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
    rw [bfGuarded_eq _ _ _ x] at h; exact h)

end IsaWitness.Release.FormsStep.DataProcImm
