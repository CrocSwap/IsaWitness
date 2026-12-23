/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Core.Export.SailLib
public import IsaWitness.Release.TwoRun.Simd.Lanes
public import IsaWitness.Release.TwoRun.Simd.Decode
public import IsaWitness.Release.Export.FormsStepSimdFp
public import IsaWitness.Release.Export.FormsStepScalarFpPrecMisc
public import IsaWitness.Release.Export.FormsStepVectorArithBasicA
public import IsaWitness.Release.Export.FormsStepVectorLogicalReg
public import IsaWitness.Release.Export.FormsStepVectorPermute
public import IsaWitness.Release.Export.FormsStepVectorTransfer

/-! Public SIMD equations for enabled execution, low vector lanes and the
corresponding form programs. The results preserve the model's draw sequence.
No statement here depends on a particular instruction stream. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.TwoRunSimdSteps
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Release.TwoRun.Simd
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

export _root_.IsaWitness.Release.TwoRun.Simd (Access FPAccess accessEnd writeEnd seen)

section Controls
open IsaWitness.Std.SimdAccess IsaWitness.Std.Regime

def controls : List Loc :=
  [.field .FeatureImpl, .pstate .SM, .bBitVec_64 .SCR_EL3, .bBitVec_64 .HCR_EL2,
   .bBitVec_64 .CPACR_EL1, .bBitVec_64 .CPTR_EL2, .bBitVec_64 .CPTR_EL3,
   .bBitVec_64 .SMCR_EL1, .bBitVec_64 .SMCR_EL2, .bBitVec_64 .SMCR_EL3]

theorem access_transport {s t : State} (h : Access s.regs)
    (eq : Agree controls s.regs t.regs) : Access t.regs := by
  have feat := IsaWitness.Std.SimdAccess.agree_features eq (by decide)
  have sm : s.regs.PSTATE.SM = t.regs.PSTATE.SM := IsaWitness.Std.SimdAccess.agree_pstateField eq .SM (by decide)
  have scr := IsaWitness.Std.agree_b64 eq .SCR_EL3 (by decide)
  have hcr := IsaWitness.Std.agree_b64 eq .HCR_EL2 (by decide)
  have cpa := IsaWitness.Std.agree_b64 eq .CPACR_EL1 (by decide)
  have cp2 := IsaWitness.Std.agree_b64 eq .CPTR_EL2 (by decide)
  have cp3 := IsaWitness.Std.agree_b64 eq .CPTR_EL3 (by decide)
  have sm1 := IsaWitness.Std.agree_b64 eq .SMCR_EL1 (by decide)
  have sm2 := IsaWitness.Std.agree_b64 eq .SMCR_EL2 (by decide)
  have sm3 := IsaWitness.Std.agree_b64 eq .SMCR_EL3 (by decide)
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  all_goals
    have e1 := h.el1
    have e2 := h.el2
    have tfp := h.tfp
    have e3 := h.el3
    have fa := h.fa64
    simp only [fullA64El1, fullA64El2, fullA64El3, el3TrapEnabled, el2TrapTfp,
      el2TrapFpenDisabled, el1FpenDisabled, hostAt, el2At, hostBits,
      el2TrapUsesFpen, hasEL2, hasEL3, nonSecure, secureEL2, secureEL2Allowed,
      streaming, featureAt, Register.SCR_EL3, Register.HCR_EL2, Register.CPACR_EL1,
      Register.CPTR_EL2, Register.CPTR_EL3, Register.SMCR_EL1, Register.SMCR_EL2,
      Register.SMCR_EL3, Regs.ref_BitVec_64, feat, sm, scr, hcr, cpa, cp2, cp3,
      sm1, sm2, sm3] at e1 e2 tfp e3 fa ⊢
    assumption

theorem access_see {r : Regs} (h : Access r) (k : Int) :
    Access (Register.SEE.set k r) :=
  ⟨⟨h.el1, h.el2, h.tfp, h.el3⟩, h.fa64⟩

theorem features_eq {ls : List Loc} {r t : Regs} (eq : Agree ls r t)
    (mem : Loc.field .FeatureImpl ∈ ls) : r.FeatureImpl = t.FeatureImpl :=
  IsaWitness.Std.SimdAccess.agree_features eq mem

theorem full_query (k : Bool → Prog) (s : State) :
    (askFullA64 k).run s =
      (k (fullA64Plan s.regs).1).run (BtiStep.bumpsState (fullA64Plan s.regs).2 s) :=
  IsaWitness.Std.SimdAccess.askFullA64_run k s

end Controls

theorem bumpsMem (ks : List Nat) (s : State) :
    (BtiStep.bumpsState ks s).mem = s.mem := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih _

theorem writeMem {n : Nat} (d : Fin 32) (v : BitVec n) (s : State) :
    (writeEnd d v s).mem = s.mem :=
  bumpsMem (writeSites s.regs) s

theorem writeRegs {n : Nat} (d : Fin 32) (v : BitVec n) (s : State) :
    ∃ z : BitVec 2048, (writeEnd d v s).regs = SimdReg.updateZ d z s.regs :=
  ⟨_, rfl⟩

theorem writeRun {n : Nat} (d : Fin 32) (v : Regs → BitVec n) (s : State) :
    (IsaWitness.Forms.Impl.SimdReg.writeV d v).run s = .ok () (writeEnd d (v s.regs) s) :=
  write_run d v s

private theorem sequenceEq (p k : Prog) :
    IsaWitness.Forms.Impl.Prog.thenProg p k = p.thenProg k := by
  induction p <;> simp_all only [IsaWitness.Forms.Impl.Prog.thenProg, Prog.thenProg]

theorem writeThen {n : Nat} (d : Fin 32) (v : Regs → BitVec n) (s : State) (k : Prog) :
    (IsaWitness.Forms.Impl.Prog.thenProg (IsaWitness.Forms.Impl.SimdReg.writeV d v) k).run s =
      k.run (writeEnd d (v s.regs) s) := by
  rw [sequenceEq, IsaWitness.Std.Prog.thenProg_run]
  simp only [Bind.bind, EStateM.bind, writeRun]

theorem vectorRun {n : Nat} (sites : List Nat) (d : Fin 32) (v : Regs → BitVec n)
    (s : State) (h : Access s.regs) :
    (IsaWitness.Forms.Impl.VectorResult.prog sites d v).run s = .ok ()
      (writeEnd d (v s.regs) (BtiStep.bumpsState sites (accessEnd s))) :=
  vector_run sites d v s h

theorem lanes {n : Nat} (d : Fin 32) (v : BitVec n) (s : State) (j : Fin 32) :
    ((writeEnd d v s).regs._Z[j]).extractLsb' 0 128 =
      if d = j then v.zeroExtend 128 else (s.regs._Z[j]).extractLsb' 0 128 :=
  write_lanes d v s j

theorem afterAccess (s : State) :
    (accessEnd s).regs = s.regs ∧ (accessEnd s).mem = s.mem :=
  ⟨IsaWitness.Std.BtiStep.bumpsState_regs _ _, bumpsMem _ _⟩

theorem checkAccess (p : Prog) (s : State) (h : Access s.regs) :
    (SimdAccess.checkAdvSimd p).run s = p.run (accessEnd s) :=
  access_run p s h

theorem fpen_run_eq (p : Prog) (s : State) (h : Access s.regs) :
    ∃ u, (SimdAccess.checkFpen p).run s = p.run u ∧ u.regs = s.regs ∧ u.mem = s.mem :=
  ⟨_, fpen_run p s h.toFPAccess, IsaWitness.Std.BtiStep.bumpsState_regs _ _, bumpsMem _ _⟩

theorem checkFpen (p : Prog) (s : State) (h : FPAccess s.regs) :
    ∃ u, (SimdAccess.checkFpen p).run s = p.run u ∧ u.regs = s.regs ∧ u.mem = s.mem :=
  ⟨_, fpen_run p s h, IsaWitness.Std.BtiStep.bumpsState_regs _ _, bumpsMem _ _⟩

theorem sequence_run (p k : Prog) (s : State) :
    (IsaWitness.Forms.Impl.Prog.thenProg p k).run s = (p.run >>= fun _ => k.run) s := by
  rw [sequenceEq, IsaWitness.Std.Prog.thenProg_run]

open IsaWitness.Forms.Impl.Forms
open VectorArithmetic VectorLogical VectorPermute

abbrev Bank := Fin 32 → BitVec 128

def bank (s : State) : Bank := fun i => (s.regs._Z[i]).extractLsb' 0 128

def sliceV (v : Bank) (i : Fin 32) (wide : Bool) : BitVec (dataSize wide) :=
  (v i).extractLsb' 0 (dataSize wide)

theorem readSlice (s : State) (i : Fin 32) (wide : Bool) :
    IsaWitness.Forms.Impl.SimdReg.readV i (dataSize wide) s.regs =
      sliceV (bank s) i wide := by
  cases wide
  · change (s.regs._Z[i]).extractLsb' 0 64 =
      ((s.regs._Z[i]).extractLsb' 0 128).extractLsb' 0 64
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp [hj]
  · change (s.regs._Z[i]).extractLsb' 0 128 =
      ((s.regs._Z[i]).extractLsb' 0 128).extractLsb' 0 128
    simp

def addV (v : Bank) (x : AddVector.Fields) : BitVec 128 :=
  let wide := AddVector.wide x
  match AddVector.geometry x with
  | none => 0
  | some g =>
    (g.packed (binaryLane g false (sliceV v (AddVector.src x) wide)
      (sliceV v (AddVector.srcM x) wide))).zeroExtend 128

theorem addV_value (s : State) (x : AddVector.Fields) :
    (AddVector.result x s.regs).zeroExtend 128 = addV (bank s) x := by
  cases h : AddVector.geometry x <;>
    simp [addV, AddVector.result, h, binaryValue, width, readSlice]

def eorV (v : Bank) (x : Eor.Fields) : BitVec 128 :=
  let wide := Eor.wide x
  (sliceV v (Eor.srcM x) wide ^^^ sliceV v (Eor.srcN x) wide).zeroExtend 128

theorem eorV_value (s : State) (x : Eor.Fields) :
    (Eor.value x s.regs).zeroExtend 128 = eorV (bank s) x := by
  simp only [Eor.value, bitValue, readSlice, eorV]

def extV (v : Bank) (x : Ext.Fields) : BitVec 128 :=
  let wide := Ext.wide x
  let lo := sliceV v (Ext.srcN x) wide
  let hi := sliceV v (Ext.srcM x) wide
  ((joined lo hi).extractLsb' (Ext.offset x) (dataSize wide)).zeroExtend 128

private theorem sliceExtract {n m : Nat} (k : Nat) (x : BitVec m) (hn : 0 < n) :
    Sail.BitVec.castWidth (m := n) (Sail.BitVec.extractLsb x
      (Sail.Int.toNatChecked ((k : Int) + n - 1)) (Sail.Int.toNatChecked k)) =
      x.extractLsb' k n := by
  have h : 0 ≤ (k : Int) + n - 1 := by omega
  have sz : ((k : Int) + n - 1).toNat - k + 1 = n := by omega
  have laws := IsaWitness.ModelIface.Core.Export.sailLibLaws
  rw [laws.toNatChecked_of_nonneg _ h, laws.toNatChecked_of_nonneg _ (Int.natCast_nonneg k),
      Int.toNat_natCast, IsaWitness.ModelIface.SailEq.extractLsb_eq]
  unfold BitVec.extractLsb
  rw [sz, laws.castWidth_eq]

theorem extV_value (s : State) (x : Ext.Fields) :
    (Ext.value x s.regs).zeroExtend 128 = extV (bank s) x := by
  have h : 0 < dataSize (Ext.wide x) := by unfold dataSize; split <;> decide
  simp only [Ext.value, readSlice, extV, sliceExtract _ _ h]

theorem read64_eq (n : BitVec 5) (r : Regs) :
    AddSubShift.rd64 n r = if n.toNat = 31 then 0 else r.gpr[n.toNat]?.getD 0 := rfl

theorem high_eq (v : BitVec 128) :
    IsaWitness.Forms.Impl.VectorHalves.hi v = v.extractLsb' 64 64 := rfl

open VectorTransfer

theorem dupScalar_src (x : DupScalar.Fields) : DupScalar.src x = x.rn.toFin := rfl

theorem indexedWidth_eq (imm : BitVec 5) :
    ElemSize.indexedWidth imm = dataSize (16 ≤b imm.toNat) := rfl

def addProgram (x : AddVector.Fields) := AddVector.exec.prog x
def extProgram (x : Ext.Fields) := Ext.exec.prog x
def moviProgram (x : Movi.Fields) := Movi.exec.prog x
def dupGeneralProgram (x : DupGeneral.Fields) := DupGeneral.exec.prog x
def dupScalarProgram (x : DupScalar.Fields) := DupScalar.exec.prog x

theorem add_program (x : AddVector.Fields) (h : (AddVector.geometry x).isSome = true) :
    AddVector.exec.prog x =
      IsaWitness.Forms.Impl.VectorResult.prog [3915,3916,3917] x.rd.toFin (AddVector.result x) := by
  simp only [AddVector.exec, h, ↓reduceIte]
  rfl

theorem ext_program (x : Ext.Fields) (h : Ext.inRange x = true) :
    Ext.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [] x.rd.toFin (Ext.value x) := by
  simp only [Ext.exec, h, ↓reduceIte]
  rfl

theorem movi_program (x : Movi.Fields) (h : Movi.option x = some .ImmediateOp_MOVI) :
    Movi.exec.prog x =
      IsaWitness.Forms.Impl.VectorResult.prog Imm.execSites x.val.rd.toFin (Movi.value x) := by
  simp only [Movi.exec, h, Option.isSome_some, ↓reduceIte]
  rfl

theorem dup_general_program (x : DupGeneral.Fields) (h : DupGeneral.valid x.imm5 x.q = true) :
    DupGeneral.exec.prog x =
      IsaWitness.Forms.Impl.VectorResult.prog [4103] x.rd.toFin (DupGeneral.result x) := by
  simp only [DupGeneral.exec, h, ↓reduceIte]
  rfl

theorem dup_scalar_program (x : DupScalar.Fields) (h : DupScalar.valid x.imm5 = true) :
    DupScalar.exec.prog x =
      IsaWitness.Forms.Impl.VectorResult.prog [4102] x.rd.toFin (DupScalar.result x) := by
  simp only [DupScalar.exec, h, ↓reduceIte]
  rfl

def loadPost := SimdFpImmediate.LdrPost.program
def storePost := SimdFpImmediate.StrPost.program
def storeReg := SimdFpRegister.Str.program

theorem loadPost_eq (x : SimdFpImmediate.LdrPost.Fields) :
    loadPost x = SimdFpImmediate.immediateProg .postIndexed true x.rt x.rn x.imm
      (SimdFpUnsigned.transferSize x.high x.size) := rfl

theorem storePost_eq (x : SimdFpImmediate.StrPost.Fields) :
    storePost x = SimdFpImmediate.immediateProg .postIndexed false x.rt x.rn x.imm
      (SimdFpUnsigned.transferSize x.high x.size) := rfl

theorem storeReg_eq (x : SimdFpRegister.Str.Fields) :
    storeReg x = SimdFpRegister.registerProg false x.rn x.rm x.rt x.optionBits x.scaleBit
      (SimdFpUnsigned.transferSize x.high x.size) := rfl

end IsaWitness.Release.Export.TwoRunSimdSteps
end
