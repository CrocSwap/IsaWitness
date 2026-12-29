/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.KitL1Frame
public import IsaWitness.Release.Export.FormsStepLeadingCountMul
public import IsaWitness.Release.Export.FormsStepLoadStoreLitPref
public import IsaWitness.Release.Export.FormsStepCrcRev
public import IsaWitness.Release.Export.FormsStepLoadStorePair
public import IsaWitness.Release.Export.KitLoadPost

/-! What CLZ, REV32, UMSUBL, LDPSW, LDRSW from a fixed place and the signed loads that move the pointer first compute, as functions of the registers. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.TwoRunClz
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open ArmFull ArmFull.Functions KitL1
set_option autoImplicit false
set_option maxRecDepth 20000

theorem clz_program (x : LeadingCount.Clz.Fields) :
    (LeadingCount.execSpec false LeadingCount.Clz.operands).prog x =
      GprResult.prog LeadingCount.sites x.Rd (LeadingCount.result false (LeadingCount.Clz.operands x)) := rfl

/-- Arm counts from the high end. HighestSetBit returns -1 for zero. -/
def zeros64 (a : BitVec 64) : BitVec 64 :=
  integer_subrange (CountLeadingZeroBits a) 63 0

def zeros32 (a : BitVec 32) : BitVec 32 :=
  integer_subrange (CountLeadingZeroBits a) 31 0

def clzV (g : Vector (BitVec 64) 31) (x : LeadingCount.Clz.Fields) : BitVec 64 :=
  if (x.sf == 1#1) = true then zeros64 (rd64G x.Rn g)
  else (zeros32 (rd32G x.Rn g)).setWidth 64

theorem clzV_value (x : LeadingCount.Clz.Fields) (r : Regs) :
    LeadingCount.result false (LeadingCount.Clz.operands x) r = clzV r.gpr x := rfl

theorem clzV_high (g : Vector (BitVec 64) 31) (rn rd : BitVec 5) :
    (clzV g ⟨0,rn,rd⟩).extractLsb' 32 32 = 0 := by
  change ((zeros32 (rd32G rn g)).setWidth 64).extractLsb' 32 32 = 0
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge _ _ (by omega : 32 ≤ 32 + i)]
  simp

open LoadStore

/-- Signed pairs take two individual reads even on a machine with LSE2. -/
theorem ldpsw_separate (lse : Bool) : (lse && !true) = false := by cases lse <;> rfl

theorem ldpsw_value (d : BitVec 32) : LdstKit.pval true d = d.signExtend 64 := by
  rfl

theorem ldpswOffset_program (x : LdpswOffset.Fields) (b : Bool)
    (distinct : LdpswOffset.ovLDP x = false) :
    LdpswOffset.D b x = EodCases.eodW b (LdstKit.pairLoadProg 32 true x.Rn x.Rt x.Rt2
      (LdpswOffset.offset x) false false false false (LdpswOffset.tc x)) := by
  simp [LdpswOffset.D, LdpswOffset.ovWB, LdpswOffset.dsz, LdstKit.pairOverlapLD,
    LdstKit.ldpOverlap, distinct]

theorem ldpswPre_program (x : LdpswPre.Fields) (b : Bool)
    (distinct : LdpswPre.ovLDP x = false) (wb : LdpswPre.ovWB x = false) :
    LdpswPre.D b x = EodCases.eodW b (LdstKit.pairLoadProg 32 true x.Rn x.Rt x.Rt2
      (LdpswPre.offset x) false true false false true) := by
  simp [LdpswPre.D, LdpswPre.dsz, LdpswPre.tc, LdstKit.pairOverlapLD, LdstKit.ldpOverlap, distinct, wb]

theorem ldpswPost_program (x : LdpswPost.Fields) (b : Bool)
    (distinct : LdpswPost.ovLDP x = false) (wb : LdpswPost.ovWB x = false) :
    LdpswPost.D b x = EodCases.eodW b (LdstKit.pairLoadProg 32 true x.Rn x.Rt x.Rt2
      (LdpswPost.offset x) true true false false true) := by
  simp [LdpswPost.D, LdpswPost.dsz, LdpswPost.tc, LdstKit.pairOverlapLD, LdstKit.ldpOverlap, distinct, wb]

/-- The classifier returns Rev on this encoding. -/
def asRev (x : Reversal.Rev32.Fields) : Reversal.Rev.Fields := ⟨1,0,x.Rn,x.Rd⟩

theorem rev32_encode (x : Reversal.Rev32.Fields) :
    Reversal.Rev.encode (asRev x) = Reversal.Rev32.encode x := by
  exact congrArg (fun p : BitVec 22 => BitVec.append (BitVec.append p x.Rn) x.Rd) (by
    change BitVec.append (BitVec.append 1#1 _) 0#1 = _
    decide +kernel)

theorem rev32_program (x : Reversal.Rev32.Fields) :
    (Reversal.Byte.execSpec Reversal.Rev.operands).prog (asRev x) =
      GprResult.prog Reversal.Byte.sites x.Rd (Reversal.Byte.value .X32 x.Rn) := rfl

def rev32V (g : Vector (BitVec 64) 31) (x : Reversal.Rev32.Fields) : BitVec 64 :=
  Reversal.Byte.swap .X32 (rd64G x.Rn g)

theorem rev32V_value (x : Reversal.Rev32.Fields) (r : Regs) :
    Reversal.Byte.value .X32 x.Rn r = rev32V r.gpr x := rfl

theorem umsubl_program (x : MultiplySubLong.Umsubl.Fields) :
    (MultiplySubLong.execSpec true MultiplySubLong.Umsubl.operands).prog x =
      GprResult.prog MultiplySubLong.sites x.Rd
        (MultiplySubLong.result true (MultiplySubLong.Umsubl.operands x)) := rfl

def umsublV (g : Vector (BitVec 64) 31) (x : MultiplySubLong.Umsubl.Fields) : BitVec 64 :=
  Multiply.low64 ((rd64G x.Ra g).toNat - ((rd32G x.Rn g).toNat : Int) * (rd32G x.Rm g).toNat)

theorem umsublV_value (x : MultiplySubLong.Umsubl.Fields) (r : Regs) :
    MultiplySubLong.result true (MultiplySubLong.Umsubl.operands x) r = umsublV r.gpr x := rfl

theorem umnegl_value (g : Vector (BitVec 64) 31) (rm rn rd : BitVec 5) :
    umsublV g ⟨rm,31,rn,rd⟩ =
      Multiply.low64 (0 - ((rd32G rn g).toNat : Int) * (rd32G rm g).toNat) := rfl

theorem signedLoad_value {n : Nat} (regsz : Nat) (d : BitVec n) :
    LdstKit.loadVal n regsz true d =
      if regsz = 64 then d.signExtend 64 else (d.signExtend 32).zeroExtend 64 := by
  unfold LdstKit.loadVal
  split <;> rfl

theorem ldrsbpre_program {real : Type} [Sail.SailReal real] (x : LdrsbImmPre.Fields) (hov : LdrsbImmPre.overlap x = false) :
    ∀ c ∈ LdrsbImmPre.data.cases, ∃ b : Bool,
      c.prog real x = BtiStep.decodePrefix LdrsbImmPre.form.seeIndex [4495, 4496, 4497]
        (EodCases.eodW b (KitLoadPost.loadWbProg 4463 4464 8 (LdrsbImmPre.regsz x) true
          x.Rn x.Rt (LdrsbImmPre.offset x) false true)) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact ⟨false, by simp [EodCases.caseB, LdrsbImmPre.D, LdrsbImmPre.dsz, LdstKit.wbOverlapLD, hov, KitLoadPost.loadWbProg]⟩
  rcases List.mem_cons.mp hc with rfl | hc
  · exact ⟨true, by simp [EodCases.caseB, LdrsbImmPre.D, LdrsbImmPre.dsz, LdstKit.wbOverlapLD, hov, KitLoadPost.loadWbProg]⟩
  cases hc

theorem ldrshpre_program {real : Type} [Sail.SailReal real] (x : LdrshImmPre.Fields) (hov : LdrshImmPre.overlap x = false) :
    ∀ c ∈ LdrshImmPre.data.cases, ∃ b : Bool,
      c.prog real x = BtiStep.decodePrefix LdrshImmPre.form.seeIndex [4504, 4505, 4506]
        (EodCases.eodW b (KitLoadPost.loadWbProg 4463 4464 16 (LdrshImmPre.regsz x) true
          x.Rn x.Rt (LdrshImmPre.offset x) false true)) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact ⟨false, by simp [EodCases.caseB, LdrshImmPre.D, LdrshImmPre.dsz, LdstKit.wbOverlapLD, hov, KitLoadPost.loadWbProg]⟩
  rcases List.mem_cons.mp hc with rfl | hc
  · exact ⟨true, by simp [EodCases.caseB, LdrshImmPre.D, LdrshImmPre.dsz, LdstKit.wbOverlapLD, hov, KitLoadPost.loadWbProg]⟩
  cases hc

theorem ldrswpre_program {real : Type} [Sail.SailReal real] (x : LdrswImmPre.Fields) (hov : LdrswImmPre.overlap x = false) :
    ∀ c ∈ LdrswImmPre.data.cases, ∃ b : Bool,
      c.prog real x = BtiStep.decodePrefix LdrswImmPre.form.seeIndex [4513, 4514, 4515]
        (EodCases.eodW b (KitLoadPost.loadWbProg 4463 4464 32 (LdrswImmPre.regsz x) true
          x.Rn x.Rt (LdrswImmPre.offset x) false true)) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact ⟨false, by simp [EodCases.caseB, LdrswImmPre.D, LdrswImmPre.dsz, LdstKit.wbOverlapLD, hov, KitLoadPost.loadWbProg]⟩
  rcases List.mem_cons.mp hc with rfl | hc
  · exact ⟨true, by simp [EodCases.caseB, LdrswImmPre.D, LdrswImmPre.dsz, LdstKit.wbOverlapLD, hov, KitLoadPost.loadWbProg]⟩
  cases hc

theorem ldrswLit_program (x : LdrswLit.Fields) :
    LdrswLit.execSpec.prog x = LdstKit.litProg 4 true x.Rt (LdrswLit.offset x) := rfl

theorem ldrswLit_value (d : BitVec 32) : LdstKit.litVal 4 true d = d.signExtend 64 := rfl

end IsaWitness.Release.Export.TwoRunClz
end
