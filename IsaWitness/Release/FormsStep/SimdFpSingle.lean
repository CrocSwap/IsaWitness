/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export
public import IsaWitness.ModelIface.Decode.Export.FormsStepSimdFp
public import IsaWitness.ModelIface.Core.Export.ModelFacts

/-! # Release.FormsStep.SimdFp: `FormData.Step` for all 21 SimdFp Load/Store forms (D1062) -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace IsaWitness.Release.FormsStep.SimdFpSingle
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep

private theorem bit1_cases (v : BitVec 1) : v = 0#1 ∨ v = 1#1 := by
  have h : v.toNat = 0 ∨ v.toNat = 1 := by omega
  rcases h with h | h
  · left; exact BitVec.eq_of_toNat_eq h
  · right; exact BitVec.eq_of_toNat_eq h

private theorem bit2_cases (v : BitVec 2) : v = 0#2 ∨ v = 1#2 ∨ v = 2#2 ∨ v = 3#2 := by
  have h : v.toNat = 0 ∨ v.toNat = 1 ∨ v.toNat = 2 ∨ v.toNat = 3 := by omega
  rcases h with h | h | h | h
  · left; exact BitVec.eq_of_toNat_eq h
  · right; left; exact BitVec.eq_of_toNat_eq h
  · right; right; left; exact BitVec.eq_of_toNat_eq h
  · right; right; right; exact BitVec.eq_of_toNat_eq h

private theorem bit3_cases (v : BitVec 3) :
    v = 0#3 ∨ v = 1#3 ∨ v = 2#3 ∨ v = 3#3 ∨ v = 4#3 ∨ v = 5#3 ∨ v = 6#3 ∨ v = 7#3 := by
  have h : v.toNat = 0 ∨ v.toNat = 1 ∨ v.toNat = 2 ∨ v.toNat = 3 ∨
      v.toNat = 4 ∨ v.toNat = 5 ∨ v.toNat = 6 ∨ v.toNat = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h
  · left; exact BitVec.eq_of_toNat_eq h
  · right; left; exact BitVec.eq_of_toNat_eq h
  · right; right; left; exact BitVec.eq_of_toNat_eq h
  · right; right; right; left; exact BitVec.eq_of_toNat_eq h
  · right; right; right; right; left; exact BitVec.eq_of_toNat_eq h
  · right; right; right; right; right; left; exact BitVec.eq_of_toNat_eq h
  · right; right; right; right; right; right; left; exact BitVec.eq_of_toNat_eq h
  · right; right; right; right; right; right; right; exact BitVec.eq_of_toNat_eq h

private theorem bti_step {f : Form} {F1 F2 : Type} {enc1 : F1 → BitVec 32}
    {enc2 : F2 → BitVec 32} {P1 : F1 → Prog} {exec2 : Forms.Impl.BtiStep.ExecSpec F2}
    (to1 : F2 → F1)
    (henc : ∀ x, enc2 x = enc1 (to1 x))
    (hP : ∀ x, exec2.prog x = P1 (to1 x))
    (hdec : SimdFpData.BtiDecodeEq f enc1 P1) :
    ∀ (c : Case F2), c ∈ Forms.Impl.BtiStep.cases exec2 f.seeIndex [] →
      ∀ (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
        (x : F2) (pc : Int) (s : State),
        UserReady f s → c.ctx.Holds s.regs →
        IsaWitness.ModelIface.Model.__DecodeA64 (real := real) pc (enc2 x) s =
          (c.prog real x).run s := by
  intro c hc real _ x pc s ready hctx
  rcases List.mem_cons.1 hc with rfl | hc
  · have hb : featureAt s.regs .FEAT_BTI = false := by
      simpa [Atom.holds] using hctx _ (List.Mem.head _)
    rw [henc x]
    change IsaWitness.ModelIface.Model.__DecodeA64 (real := real) pc (enc1 (to1 x)) s =
      (IsaWitness.Std.BtiStep.decodePrefix f.seeIndex []
        (IsaWitness.Std.EodCases.eodW false (exec2.prog x))).run s
    rw [hP x]
    exact hdec false real (to1 x) pc s ready hb
  · rcases List.mem_cons.1 hc with rfl | hc
    · have hb : featureAt s.regs .FEAT_BTI = true := by
        simpa [Atom.holds] using hctx _ (List.Mem.head _)
      rw [henc x]
      change IsaWitness.ModelIface.Model.__DecodeA64 (real := real) pc (enc1 (to1 x)) s =
        (IsaWitness.Std.BtiStep.decodePrefix f.seeIndex []
          (IsaWitness.Std.EodCases.eodW true (exec2.prog x))).run s
      rw [hP x]
      exact hdec true real (to1 x) pc s ready hb
    · cases hc

private theorem eod_step {f : Form} {F1 F2 : Type} {enc1 : F1 → BitVec 32}
    {enc2 : F2 → BitVec 32} {D1 : Bool → F1 → Prog} {D2 : Bool → F2 → Prog}
    (to1 : F2 → F1)
    (henc : ∀ x, enc2 x = enc1 (to1 x))
    (hD : ∀ b x, D2 b x = D1 b (to1 x))
    (hdec : SimdFpData.EodDecodeEq f enc1 D1) :
    ∀ (c : Case F2), c ∈ Forms.Impl.EodCases.cases D2 f.seeIndex [] →
      ∀ (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
        (x : F2) (pc : Int) (s : State),
        UserReady f s → c.ctx.Holds s.regs →
        IsaWitness.ModelIface.Model.__DecodeA64 (real := real) pc (enc2 x) s =
          (c.prog real x).run s := by
  intro c hc real _ x pc s ready hctx
  rcases List.mem_cons.1 hc with rfl | hc
  · have hb : featureAt s.regs .FEAT_BTI = false := by
      simpa [Atom.holds] using hctx _ (List.Mem.head _)
    rw [henc x]
    change IsaWitness.ModelIface.Model.__DecodeA64 (real := real) pc (enc1 (to1 x)) s =
      (IsaWitness.Std.BtiStep.decodePrefix f.seeIndex [] (D2 false x)).run s
    rw [hD false x]
    exact hdec false real (to1 x) pc s ready hb
  · rcases List.mem_cons.1 hc with rfl | hc
    · have hb : featureAt s.regs .FEAT_BTI = true := by
        simpa [Atom.holds] using hctx _ (List.Mem.head _)
      rw [henc x]
      change IsaWitness.ModelIface.Model.__DecodeA64 (real := real) pc (enc1 (to1 x)) s =
        (IsaWitness.Std.BtiStep.decodePrefix f.seeIndex [] (D2 true x)).run s
      rw [hD true x]
      exact hdec true real (to1 x) pc s ready hb
    · cases hc

private theorem kind_eq (opt : BitVec 3) :
    Forms.Impl.Forms.AddSubExtend.kind opt = LoadStoreRegKit.kind opt := by
  rcases bit3_cases opt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem regValue_eq (ext : IsaWitness.ModelIface.Model.ExtendType) (sh : Nat)
    (v : BitVec 64) :
    Forms.Impl.Forms.AddSubExtend.regValue ext sh v = LoadStoreRegKit.regValue ext sh v := by
  cases ext <;> rfl

private theorem regProg_eq (load : Bool) (rn rm rt : BitVec 5) (opt : BitVec 3)
    (scaled : BitVec 1) (high : BitVec 1) (size : BitVec 2) :
    Forms.SimdFpRegister.registerProg load rn rm rt opt scaled
      (Forms.SimdFpUnsigned.transferSize high size) =
    SimdFpData.Forms.SimdFpRegister.registerProg load rn rm rt opt scaled
      (SimdFpData.Forms.SimdFpUnsigned.transferSize high size) := by
  rcases bit1_cases high with rfl | rfl <;>
    rcases bit2_cases size with rfl | rfl | rfl | rfl <;>
    rcases bit1_cases scaled with rfl | rfl
  all_goals
    unfold Forms.SimdFpRegister.registerProg SimdFpData.Forms.SimdFpRegister.registerProg
      Forms.SimdFpUnsigned.transferSize SimdFpData.Forms.SimdFpUnsigned.transferSize
    simp only [beq_iff_eq, BitVec.reduceEq, ↓reduceIte]
    try (first
    | rfl
    | (cases h : Forms.SimdFpRegister.optionInvalid opt
       · simp only [Bool.false_eq_true, ↓reduceIte]
         unfold Forms.Impl.LdstKit.registerVectorProg SimdFpData.LdstKit.registerVectorProg
         congr 1; funext r
         rw [kind_eq, regValue_eq]
       · simp only [↓reduceIte]))

private theorem pair_action_eq (rank : Int) (k1 : Forms.Impl.LdstKit.PairAction → Prog)
    (k2 : SimdFpData.LdstKit.PairAction → Prog)
    (hs : k1 .stop = k2 .stop) (hu : k1 .undefined = k2 .undefined)
    (ht : ∀ b, k1 (.transfer b) = k2 (.transfer b)) :
    k1 (Forms.Impl.LdstKit.pairAction rank) = k2 (SimdFpData.LdstKit.pairAction rank) := by
  unfold Forms.Impl.LdstKit.pairAction SimdFpData.LdstKit.pairAction
  split
  · exact hs
  · split
    · exact hu
    · exact ht true

private theorem pair_overlap_eq (ov : Bool) (k1 : Forms.Impl.LdstKit.PairAction → Prog)
    (k2 : SimdFpData.LdstKit.PairAction → Prog)
    (hs : k1 .stop = k2 .stop) (hu : k1 .undefined = k2 .undefined)
    (ht : ∀ b, k1 (.transfer b) = k2 (.transfer b)) :
    Forms.Impl.LdstKit.pairOverlap ov k1 = SimdFpData.LdstKit.pairOverlap ov k2 := by
  cases ov
  · exact ht false
  · unfold Forms.Impl.LdstKit.pairOverlap SimdFpData.LdstKit.pairOverlap
    simp only [↓reduceIte]
    congr 1; congr 1; funext r
    exact pair_action_eq r k1 k2 hs hu ht



public theorem step_simdfp_literal : Forms.SimdFpLiteral.data.Step :=
  bti_step (fun x : Forms.SimdFpLiteral.Fields =>
      (⟨x.opc, x.imm, x.rt⟩ : SimdFpData.Forms.SimdFpLiteral.Fields))
    (fun _ => rfl)
    (fun x => by
      rcases x with ⟨opc, imm, rt⟩
      rcases bit2_cases opc with rfl | rfl | rfl | rfl <;> rfl)
    SimdFpSingleForms.Literal.decode_eq

public theorem step_simdfp_ldapur : Forms.SimdFpOrdered.Ldapur.data.Step :=
  bti_step (fun x : Forms.SimdFpOrdered.Ldapur.Fields =>
      (⟨x.size, x.high, x.imm, x.rn, x.rt⟩ : SimdFpData.Forms.SimdFpOrdered.Ldapur.Fields))
    (fun _ => rfl)
    (fun x => by
      rcases x with ⟨size, high, imm, rn, rt⟩
      rcases bit1_cases high with rfl | rfl <;>
        rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rfl)
    SimdFpSingleForms.Ordered.Ldapur.decode_eq

public theorem step_simdfp_stlur : Forms.SimdFpOrdered.Stlur.data.Step :=
  bti_step (fun x : Forms.SimdFpOrdered.Stlur.Fields =>
      (⟨x.size, x.high, x.imm, x.rn, x.rt⟩ : SimdFpData.Forms.SimdFpOrdered.Stlur.Fields))
    (fun _ => rfl)
    (fun x => by
      rcases x with ⟨size, high, imm, rn, rt⟩
      rcases bit1_cases high with rfl | rfl <;>
        rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rfl)
    SimdFpSingleForms.Ordered.Stlur.decode_eq

public theorem step_simdfp_ldr_reg : Forms.SimdFpRegister.Ldr.data.Step :=
  bti_step (P1 := SimdFpData.Forms.SimdFpRegister.Ldr.program)
    (fun x : Forms.SimdFpRegister.Ldr.Fields =>
      (⟨x.size, x.high, x.rm, x.optionBits, x.scaleBit, x.rn, x.rt⟩ :
        SimdFpData.Forms.SimdFpRegister.Ldr.Fields))
    (fun _ => rfl)
    (fun x => regProg_eq true x.rn x.rm x.rt x.optionBits x.scaleBit x.high x.size)
    SimdFpSingleForms.Register.Ldr.decode_eq

public theorem step_simdfp_str_reg : Forms.SimdFpRegister.Str.data.Step :=
  bti_step (P1 := SimdFpData.Forms.SimdFpRegister.Str.program)
    (fun x : Forms.SimdFpRegister.Str.Fields =>
      (⟨x.size, x.high, x.rm, x.optionBits, x.scaleBit, x.rn, x.rt⟩ :
        SimdFpData.Forms.SimdFpRegister.Str.Fields))
    (fun _ => rfl)
    (fun x => regProg_eq false x.rn x.rm x.rt x.optionBits x.scaleBit x.high x.size)
    SimdFpSingleForms.Register.Str.decode_eq

public theorem step_simdfp_ldr_unsigned : Forms.SimdFpUnsigned.Ldr.data.Step :=
  bti_step (fun x : Forms.SimdFpUnsigned.Ldr.Fields =>
      (⟨x.size, x.high, x.imm, x.rn, x.rt⟩ : SimdFpData.Forms.SimdFpUnsigned.Ldr.Fields))
    (fun _ => rfl)
    (fun x => by
      rcases x with ⟨size, high, imm, rn, rt⟩
      rcases bit1_cases high with rfl | rfl <;>
        rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rfl)
    SimdFpSingleForms.Unsigned.Ldr.decode_eq

public theorem step_simdfp_str_unsigned : Forms.SimdFpUnsigned.Str.data.Step :=
  bti_step (fun x : Forms.SimdFpUnsigned.Str.Fields =>
      (⟨x.size, x.high, x.imm, x.rn, x.rt⟩ : SimdFpData.Forms.SimdFpUnsigned.Str.Fields))
    (fun _ => rfl)
    (fun x => by
      rcases x with ⟨size, high, imm, rn, rt⟩
      rcases bit1_cases high with rfl | rfl <;>
        rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rfl)
    SimdFpSingleForms.Unsigned.Str.decode_eq


end IsaWitness.Release.FormsStep.SimdFpSingle
