/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export
public import IsaWitness.ModelIface.Decode.Export.FormsStepSimd
public import IsaWitness.ModelIface.Core.Export.ModelFacts

/-! # Release.FormsStep.VectorKit: shared `FormData.Step` bridge helpers for
    VectorPermute / VectorTransfer / VectorLogical / VectorArithmetic (D1080/D1082) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorKit
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep

public theorem fld_eq_extract (w : BitVec 32) (lo len : Nat) :
    IsaWitness.ModelIface.Decode.SimdRouting.fld w lo len = w.extractLsb' lo len := rfl

public theorem bit1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  have h : x.toNat < 2 := x.isLt
  have : x.toNat = 0 ∨ x.toNat = 1 := by omega
  rcases this with h0 | h1
  · exact Or.inl (BitVec.eq_of_toNat_eq h0)
  · exact Or.inr (BitVec.eq_of_toNat_eq h1)

public theorem bit2_cases (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  have h : x.toNat < 4 := x.isLt
  have : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 := by omega
  rcases this with h0 | h1 | h2 | h3
  · exact Or.inl (BitVec.eq_of_toNat_eq h0)
  · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h1))
  · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h2)))
  · exact Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h3)))

public theorem bti_split {F : Type} {exec : IsaWitness.Forms.Impl.BtiStep.ExecSpec F}
    {see : Int} {pre : List Nat}
    {c : Case F} (hc : c ∈ IsaWitness.Forms.Impl.BtiStep.cases exec see pre)
    {s : State} (hctx : c.ctx.Holds s.regs) :
    (c = IsaWitness.Forms.Impl.BtiStep.caseOff exec see pre ∧
      featureAt s.regs .FEAT_BTI = false) ∨
    (c = IsaWitness.Forms.Impl.BtiStep.caseOn exec see pre ∧
      featureAt s.regs .FEAT_BTI = true) := by
  rcases List.mem_cons.1 hc with rfl | hc
  · exact Or.inl ⟨rfl, by simpa [Atom.holds] using hctx _ (List.Mem.head _)⟩
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact Or.inr ⟨rfl, by simpa [Atom.holds] using hctx _ (List.Mem.head _)⟩
    · cases hc

public theorem fieldReadyBti_split {F : Type}
    {exec : IsaWitness.Forms.Impl.BtiStep.ExecSpec F}
    {see : Int} {sites : F → List Nat}
    {c : Case F}
    (hc : c ∈ IsaWitness.Forms.Impl.FieldReadyBtiStep.cases exec see sites)
    {real : Type} [IsaWitness.ModelIface.Model.SailReal real] (x : F)
    {s : State} (hctx : c.ctx.Holds s.regs) :
    (c.prog real x = (IsaWitness.Forms.Impl.BtiStep.caseOff exec see (sites x)).prog real x ∧
      featureAt s.regs .FEAT_BTI = false) ∨
    (c.prog real x = (IsaWitness.Forms.Impl.BtiStep.caseOn exec see (sites x)).prog real x ∧
      featureAt s.regs .FEAT_BTI = true) := by
  rcases List.mem_cons.1 hc with rfl | hc
  · exact Or.inl ⟨rfl, by simpa [Atom.holds] using hctx _ (List.Mem.head _)⟩
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact Or.inr ⟨rfl, by simpa [Atom.holds] using hctx _ (List.Mem.head _)⟩
    · cases hc

public theorem realEod_split {F : Type}
    {body : IsaWitness.Forms.Impl.Forms.ScalarFP.Sign.RealEndOfDecode.Program F}
    {see : Int} {c : Case F}
    (hc : c ∈ IsaWitness.Forms.Impl.Forms.ScalarFP.Sign.RealEndOfDecode.cases body see)
    {s : State} (hctx : c.ctx.Holds s.regs) :
    (c = IsaWitness.Forms.Impl.Forms.ScalarFP.Sign.RealEndOfDecode.caseB body see false ∧
      featureAt s.regs .FEAT_BTI = false) ∨
    (c = IsaWitness.Forms.Impl.Forms.ScalarFP.Sign.RealEndOfDecode.caseB body see true ∧
      featureAt s.regs .FEAT_BTI = true) := by
  rcases List.mem_cons.1 hc with rfl | hc
  · exact Or.inl ⟨rfl, by simpa [Atom.holds] using hctx _ (List.Mem.head _)⟩
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact Or.inr ⟨rfl, by simpa [Atom.holds] using hctx _ (List.Mem.head _)⟩
    · cases hc

public theorem vectorResult_prog_eq {n : Nat} (sites : List Nat) (dst : Fin 32)
    {v1 v2 : IsaWitness.ModelIface.Model.Regs → BitVec n}
    (hv : ∀ r, v1 r = v2 r) :
    IsaWitness.Forms.Impl.VectorResult.prog sites dst v1 =
    IsaWitness.Std.VectorResult.prog sites dst v2 := by
  have h : v1 = v2 := funext hv
  subst h
  rfl

public theorem moveProg_eq (lane : Nat) (d : BitVec 5)
    {v1 v2 : IsaWitness.ModelIface.Model.Regs → BitVec 64}
    (hv : ∀ r, v1 r = v2 r) :
    IsaWitness.Forms.Impl.Forms.VectorTransfer.moveProg lane d v1 =
    VectorTransferKernel.moveProg lane d v2 := by
  have h : v1 = v2 := funext hv
  subst h
  rfl


public theorem caseOff_eq {F : Type} {exec : IsaWitness.Forms.Impl.BtiStep.ExecSpec F}
    {see : Int} {pre : List Nat} {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    {x : F} {p : Prog} (hp : exec.prog x = p) :
    (IsaWitness.Forms.Impl.BtiStep.caseOff exec see pre).prog real x =
    Prog.setRegs (fun _ r => IsaWitness.ModelIface.Model.Register.SEE.set see r) [.bInt .SEE]
      (IsaWitness.Std.BtiStep.bumps pre (IsaWitness.Std.EodCases.eodW false p)) := by
  subst hp; rfl

public theorem caseOn_eq {F : Type} {exec : IsaWitness.Forms.Impl.BtiStep.ExecSpec F}
    {see : Int} {pre : List Nat} {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    {x : F} {p : Prog} (hp : exec.prog x = p) :
    (IsaWitness.Forms.Impl.BtiStep.caseOn exec see pre).prog real x =
    Prog.setRegs (fun _ r => IsaWitness.ModelIface.Model.Register.SEE.set see r) [.bInt .SEE]
      (IsaWitness.Std.BtiStep.bumps pre (IsaWitness.Std.EodCases.eodW true p)) := by
  subst hp; rfl


public theorem vectorLanes_insert_eq {w : Nat} (acc : BitVec w) (j bits : Nat)
    (v : BitVec bits) :
    IsaWitness.Forms.Impl.VectorLanes.insert acc j bits v =
    IsaWitness.Std.VectorLanes.insert acc j bits v := rfl

public theorem vectorLanes_element_eq {w : Nat} (x : BitVec w) (j bits : Nat) :
    IsaWitness.Forms.Impl.VectorLanes.element x j bits =
    IsaWitness.Std.VectorLanes.element x j bits := rfl

public theorem list_foldl_congr {α β : Type} {f g : α → β → α}
    (h : ∀ a b, f a b = g a b) (init : α) (xs : List β) :
    xs.foldl f init = xs.foldl g init := by
  have hfg : f = g := funext fun a => funext fun b => h a b
  subst hfg
  rfl

end IsaWitness.Release.FormsStep.VectorKit
