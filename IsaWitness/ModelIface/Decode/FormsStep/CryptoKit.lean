/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FixedBits

/-! # Shared helpers for `FormsStep.Crypto*` (D1005) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
set_option autoImplicit false

namespace IsaWitness.ModelIface.Decode.FormsStep.CryptoKit

/-- Pure bit-vector left rotation matching `ROL`. -/
def rotateLeft {w : Nat} (x : BitVec w) (amount : Nat) : BitVec w :=
  if amount == 0 then x else ROR x (w - amount)

/-- Setting `SEE` does not affect `featureAt`. -/
theorem featureAt_see (v : Int) (r : Regs) (f : Feature) :
    featureAt (Register.SEE.set v r) f = featureAt r f := rfl

/-- `IsFeatureImplemented` evaluates to `featureAt`. -/
theorem feature_run (f : Feature) (s : State) :
    IsFeatureImplemented f s = .ok (featureAt s.regs f) s := rfl

/-- `ROL` evaluates to `rotateLeft`. -/
theorem rotateLeft_run {w : Nat} (x : BitVec w) (amount : Nat) (h : amount ≤ w) (s : State) :
    ROL x amount s = .ok (rotateLeft x amount) s := by
  have hi : (0 : Int) ≤ (amount : Int) := by omega
  have hw : (amount : Int) ≤ (w : Int) := by omega
  simp [ROL, rotateLeft, ArmFull.assert, PreSail.assert, Sail.BitVec.length, hi, hw,
    bind, EStateM.bind, pure, EStateM.pure, Sail.BitVec.castWidth_eq]

/-- Overwrite byte `i` of `acc` with `value i`. -/
def writeByte {width : Nat} (value : Nat → BitVec 8) (i : Nat) (acc : BitVec width) :
    BitVec width :=
  Sail.set_slice 8 acc (8 * i) (value i)

/-- Fold `count` consecutive byte writes into `init`. -/
def foldBytes {width : Nat} (count : Nat) (value : Nat → BitVec 8) (init : BitVec width) :
    BitVec width :=
  (List.range' 0 count).foldl (fun acc i => writeByte value i acc) init

theorem get_writeByte {width pos : Nat} (h : pos < width) (value : Nat → BitVec 8)
    (i : Nat) (acc : BitVec width) :
    (writeByte value i acc).getLsbD pos =
      if 8 * i ≤ pos ∧ pos < 8 * i + 8 then (value i).getLsbD (pos - 8 * i)
      else acc.getLsbD pos := by
  simp only [writeByte, Sail.set_slice, Sail.BitVec.updateSubrange', BitVec.zeroExtend,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, h, decide_true, Bool.true_and]
  by_cases lo : pos < 8 * i
  · have hn : ¬ 8 * i ≤ pos := by omega
    simp [lo, hn]
  by_cases hi : pos < 8 * i + 8
  · have h₁ : 8 * i ≤ pos := by omega
    have h₂ : pos - 8 * i < 8 := by omega
    have h₃ : pos - 8 * i < width := by omega
    simp [lo, hi, h₁, h₂, h₃]
  · have h₂ : ¬ pos - 8 * i < 8 := by omega
    have hb : (value i).getLsbD (pos - 8 * i) = false := by
      rw [BitVec.getLsbD_eq_getMsbD]
      simp [h₂]
    simp [lo, hi, h₂, hb]

private theorem foldBytes_agree {width pos : Nat} (h : pos < width) (value : Nat → BitVec 8)
    (left right : BitVec width) (lanes : List Nat)
    (covered : left.getLsbD pos = right.getLsbD pos ∨
      ∃ i ∈ lanes, 8 * i ≤ pos ∧ pos < 8 * i + 8) :
    (lanes.foldl (fun acc i => writeByte value i acc) left).getLsbD pos =
      (lanes.foldl (fun acc i => writeByte value i acc) right).getLsbD pos := by
  induction lanes generalizing left right with
  | nil => simpa using covered
  | cons i rest ih =>
    simp only [List.foldl_cons]
    apply ih
    rcases covered with agree | ⟨j, hj, hj'⟩
    · left
      simp only [get_writeByte h, agree]
    · rcases List.mem_cons.mp hj with rfl | hmem
      · left
        simp [get_writeByte h, hj']
      · exact Or.inr ⟨j, hmem, hj'⟩

/-- A complete byte fold is independent of its initial seed. -/
theorem foldBytes_seed {width count : Nat} (h : width ≤ 8 * count) (value : Nat → BitVec 8)
    (init : BitVec width) :
    foldBytes count value init = foldBytes count value 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro pos hp
  apply foldBytes_agree hp
  right
  refine ⟨pos / 8, ?_, by omega, by omega⟩
  rw [List.mem_range']
  exact ⟨pos / 8, by omega, by simp⟩

/-- Feature-gated `eodStep` (feature checked AFTER `__ArmCertEndOfDecode`). -/
theorem featureVectorResultStep
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
    {real : Type} [Sail.SailReal real]
    {form : Form} {word : BitVec 32} {pc : Int} {s : State}
    {preSites sites : List Nat} {n : Nat} {feat : Feature}
    {dst : Fin 32} {value : Regs → BitVec n} {m : SailM Unit} {bti : Bool}
    (ready : UserReady form s) (hbti : featureAt s.regs .FEAT_BTI = bti)
    (hwidth : SimdReg.Width n)
    (hdecTrue : featureAt s.regs feat = true →
      (__DecodeA64 (real := real) pc word : SailM Unit) s =
        EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => m)
          (BtiStep.bumpsState preSites { s with regs := Register.SEE.set form.seeIndex s.regs }))
    (hdecFalse : featureAt s.regs feat = false →
      (__DecodeA64 (real := real) pc word : SailM Unit) s =
        EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ()))
          (BtiStep.bumpsState preSites { s with regs := Register.SEE.set form.seeIndex s.regs }))
    (heq : VectorResult.ResultEquation m sites dst value) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set form.seeIndex r) [.bInt .SEE]
        (BtiStep.bumps preSites
          (EodCases.eodW bti
            (.test (fun st => featureAt st.regs feat)
              (VectorResult.prog sites dst value)
              (.raise (fun _ => .Error_Undefined ())))))).run s := by
  have hbumps : ∀ (ks : List Nat) (u : State), (BtiStep.bumpsState ks u).regs = u.regs := by
    intro ks; induction ks with
    | nil => intro _; rfl
    | cons k ks ih => intro u; exact ih (bumpState k u)
  have hregs :
      (BtiStep.bumpsState preSites
        { s with regs := Register.SEE.set form.seeIndex s.regs }).regs =
        Register.SEE.set form.seeIndex s.regs := hbumps preSites _
  cases hf : featureAt s.regs feat
  · refine eodStep ready hbti (hdecFalse hf) ?_
    have hf' : featureAt
        (BtiStep.bumpsState preSites
          { s with regs := Register.SEE.set form.seeIndex s.regs }).regs feat = false := by
      rw [hregs]; exact hf
    simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      hf', Bool.false_eq_true, ite_false]
    rfl
  · refine eodStep ready hbti (hdecTrue hf) ?_
    have hf' : featureAt
        (BtiStep.bumpsState preSites
          { s with regs := Register.SEE.set form.seeIndex s.regs }).regs feat = true := by
      rw [hregs]; exact hf
    simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      hf', ite_true]
    exact hVR.result_run hwidth heq _ (hRdy.preparedConfig ready form.seeIndex preSites)

/-- Feature-gated `eodStep` (feature checked BEFORE `__ArmCertEndOfDecode`). -/
theorem featureBeforeEodVectorResultStep
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
    {real : Type} [Sail.SailReal real]
    {form : Form} {word : BitVec 32} {pc : Int} {s : State}
    {preSites sites : List Nat} {n : Nat} {feat : Feature}
    {dst : Fin 32} {value : Regs → BitVec n} {m : SailM Unit} {bti : Bool}
    (ready : UserReady form s) (hbti : featureAt s.regs .FEAT_BTI = bti)
    (hwidth : SimdReg.Width n)
    (hdecTrue : featureAt s.regs feat = true →
      (__DecodeA64 (real := real) pc word : SailM Unit) s =
        EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => m)
          (BtiStep.bumpsState preSites { s with regs := Register.SEE.set form.seeIndex s.regs }))
    (hdecFalse : featureAt s.regs feat = false →
      (__DecodeA64 (real := real) pc word : SailM Unit) s =
        sailThrow (.Error_Undefined ())
          (BtiStep.bumpsState preSites { s with regs := Register.SEE.set form.seeIndex s.regs }))
    (heq : VectorResult.ResultEquation m sites dst value) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set form.seeIndex r) [.bInt .SEE]
        (BtiStep.bumps preSites
          (.test (fun st => featureAt st.regs feat)
            (EodCases.eodW bti (VectorResult.prog sites dst value))
            (.raise (fun _ => .Error_Undefined ()))))).run s := by
  have hbumps : ∀ (ks : List Nat) (u : State), (BtiStep.bumpsState ks u).regs = u.regs := by
    intro ks; induction ks with
    | nil => intro _; rfl
    | cons k ks ih => intro u; exact ih (bumpState k u)
  have hregs :
      (BtiStep.bumpsState preSites
        { s with regs := Register.SEE.set form.seeIndex s.regs }).regs =
        Register.SEE.set form.seeIndex s.regs := hbumps preSites _
  have hrunBumps : ∀ (ks : List Nat) (p : Prog) (u : State),
      (BtiStep.bumps ks p).run u = p.run (BtiStep.bumpsState ks u) := by
    intro ks; induction ks with
    | nil => intro _ _; rfl
    | cons k ks ih => intro p u; exact ih p (bumpState k u)
  cases hf : featureAt s.regs feat
  · rw [hdecFalse hf]
    have hf' : featureAt
        (BtiStep.bumpsState preSites
          { s with regs := Register.SEE.set form.seeIndex s.regs }).regs feat = false := by
      rw [hregs]; exact hf
    simp only [Prog.run, Prog.setRegs, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, set, MonadStateOf.set, EStateM.set, hrunBumps, bind, EStateM.bind,
      get, getThe,
      MonadStateOf.get, EStateM.get, hf', Bool.false_eq_true, ite_false]
    rfl
  · have hstep := eodStep ready hbti (hdecTrue hf)
      (hVR.result_run hwidth heq _ (hRdy.preparedConfig ready form.seeIndex preSites))
    have hf' : featureAt
        (BtiStep.bumpsState preSites
          { s with regs := Register.SEE.set form.seeIndex s.regs }).regs feat = true := by
      rw [hregs]; exact hf
    rw [hstep]
    simp only [Prog.run, Prog.setRegs, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, set, MonadStateOf.set, EStateM.set, hrunBumps, bind, EStateM.bind,
      get, getThe,
      MonadStateOf.get, EStateM.get, hf', ite_true]

end IsaWitness.ModelIface.Decode.FormsStep.CryptoKit
