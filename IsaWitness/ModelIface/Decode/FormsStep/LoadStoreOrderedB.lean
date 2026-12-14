/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedBKit

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.BtiStep IsaWitness.Std.MemStep
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.LdstRouting IsaWitness.ModelIface.Decode.LdstSegments
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedKit
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedBKit
open IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Ordered.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Single.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescAtomicEL0.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts
open IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts
open IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1
open IsaWitness.ModelIface.ModelFacts.Add.LoadStoreKits.Facts
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Ordered.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Single.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescAtomicEL0.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]
  [IsaWitness.ModelIface.ModelFacts.Add.LoadStoreKits.Facts]

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedB

namespace LDAPUR


abbrev form : Form :=
    .«ldapur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl»

structure Fields where
  sf : BitVec 1
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 1#1 +++ x.sf +++ 202#9 +++ x.imm9 +++ 0#2 +++ x.Rn +++ x.Rt

private theorem field_sf (x : Fields) : (encode x).extractLsb' 30 1 = x.sf := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_imm9 (x : Fields) : (encode x).extractLsb' 12 9 = x.imm9 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 9 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rn (x : Fields) : (encode x).extractLsb' 5 5 = x.Rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rt (x : Fields) : (encode x).extractLsb' 0 5 = x.Rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xBFE00C00#32 = 0x99400000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

def dsz (x : Fields) : Nat := if x.sf = 1#1 then 64 else 32

noncomputable def body (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl (dsz x) .MemOp_LOAD
      x.Rn.toNat (sign_extend x.imm9 64) false (dsz x) false false x.Rt.toNat (x.Rn.toNat != 31)
      false false

def prog (x : Fields) : Prog := ldapurLoadProg (dsz x) (dsz x) false x.Rn x.Rt (sign_extend x.imm9
    64)

private theorem decode_eq : DecodeEq encode body form.seeIndex [4401, 4402, 4403] := by
  intro real _ x pc s ready
  have pinned : encode x &&& 0xBFE00C00#32 = 0x99400000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 3 < segments.length := by change 3 < 9; decide
  let arm := List.get segments[3] ⟨7, by change 7 < 28; decide⟩
  have winner : segments[3].find? (fun entry => entry.route.see == 555) = some arm := rfl
  have certificate : certifiedSegment catalog 3 0xBFE00C00#32 0x99400000#32 none 555 = true := by
      decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 3 segmentIndex none 555 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true ready) certificate
        winner
  rw [exactCall]
  have h_size : (encode x).extractLsb' 30 2 = 1#1 +++ x.sf := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have h_opc : (encode x).extractLsb' 22 2 = 1#2 := sliceOfMask (lo := 22) (len := 2) pinned (by
      decide)
  change decode_ldapur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl
      (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice
      (encode x) 12 9) (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2) _ = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, h_opc, h_size]
  unfold decode_ldapur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl
  dsimp only
  refine (bind_dead _ _ _ (bumpState 4401 { s with regs := Register.SEE.set form.seeIndex s.regs })
      default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4402 (bumpState 4401 
      { s with regs := Register.SEE.set form.seeIndex s.regs })) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  have h31 := int_bne31 x.Rn.toNat
  rcases hsf : x.sf.toNat with _ | _
  · have h0 : x.sf = 0#1 := by bv_omega
    unfold body dsz; rw [h0]
    have ha1 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (1#1 +++ 0#1) 1]) == 0#1) = false :=
        by decide
    have ha0 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (1#1 +++ 0#1) 0]) == 1#1) = false :=
        by decide
    simp (config := {decide := true}) only [ha1, ha0, h31, pure_bind, ↓reduceIte,
        Bool.false_eq_true, Bool.false_and, Bool.and_false, reduceCtorEq, BitVec.reduceAppend,
        BitVec.reduceBEq, Bool.true_and]
    refine (bind_dead _ _ _ (bumpsState [4401, 4402, 4403] 
        { s with regs := Register.SEE.set form.seeIndex s.regs }) default ?_ ?_).trans ?_
    · exact ⟨_, rfl⟩
    · intro _ _; rfl
    simp (config := {decide := true}) only [Sail.Int.toNatChecked, Int.natCast_nonneg,
        Int.toNat_natCast, Bool.and_false, Bool.false_and, Bool.true_and, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte, pure_bind]; rfl
  · have h1 : x.sf = 1#1 := by bv_omega
    unfold body dsz; rw [h1]
    have ha1 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (1#1 +++ 1#1) 1]) == 0#1) = false :=
        by decide
    have ha0 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (1#1 +++ 1#1) 0]) == 1#1) = true :=
        by decide
    simp (config := {decide := true}) only [ha1, ha0, h31, pure_bind, ↓reduceIte,
        Bool.false_eq_true, Bool.false_and, Bool.and_false, reduceCtorEq, BitVec.reduceAppend,
        BitVec.reduceBEq, Bool.true_and]
    refine (bind_dead _ _ _ (bumpsState [4401, 4402, 4403] 
        { s with regs := Register.SEE.set form.seeIndex s.regs }) default ?_ ?_).trans ?_
    · exact ⟨_, rfl⟩
    · intro _ _; rfl
    simp (config := {decide := true}) only [Sail.Int.toNatChecked, Int.natCast_nonneg,
        Int.toNat_natCast, Bool.and_false, Bool.false_and, Bool.true_and, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte, pure_bind]; rfl

private theorem exec_eq : ExecEqM body prog := by
  intro x s hm
  rcases hsf : x.sf.toNat with _ | _
  · have h0 : x.sf = 0#1 := by bv_omega
    simp only [body, prog, dsz, h0, reduceCtorEq, ↓reduceIte]
    exact ldapurLoad_run 32 32 false (by decide) (by decide) (by decide) x.Rn x.Rt (sign_extend
        x.imm9 64) s hm
  · have h1 : x.sf = 1#1 := by bv_omega
    simp only [body, prog, dsz, h1, ↓reduceIte]
    exact ldapurLoad_run 64 64 false (by decide) (by decide) (by decide) x.Rn x.Rt (sign_extend
        x.imm9 64) s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (prog x)) [4401, 4402, 4403]
    :=
  bti_eod_run decode_eq exec_eq
end LDAPUR

namespace LDAPURB


abbrev form : Form :=
    .«ldapurb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl»

structure Fields where
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 202#11 +++ x.imm9 +++ 0#2 +++ x.Rn +++ x.Rt

private theorem field_imm9 (x : Fields) : (encode x).extractLsb' 12 9 = x.imm9 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 9 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rn (x : Fields) : (encode x).extractLsb' 5 5 = x.Rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rt (x : Fields) : (encode x).extractLsb' 0 5 = x.Rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xFFE00C00#32 = 0x19400000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

noncomputable def body (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl 8 .MemOp_LOAD
      x.Rn.toNat (sign_extend x.imm9 64) false 32 false false x.Rt.toNat (x.Rn.toNat != 31) false
      false

def prog (x : Fields) : Prog := ldapurLoadProg 8 32 false x.Rn x.Rt (sign_extend x.imm9 64)

private theorem decode_eq : DecodeEq encode body form.seeIndex [4404, 4405, 4406] := by
  intro real _ x pc s ready
  have pinned : encode x &&& 0xFFE00C00#32 = 0x19400000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 3 < segments.length := by change 3 < 9; decide
  let arm := List.get segments[3] ⟨8, by change 8 < 28; decide⟩
  have winner : segments[3].find? (fun entry => entry.route.see == 556) = some arm := rfl
  have certificate : certifiedSegment catalog 3 0xFFE00C00#32 0x19400000#32 none 556 = true := by
      decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 3 segmentIndex none 556 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true ready) certificate
        winner
  rw [exactCall]
  have h_size : (encode x).extractLsb' 30 2 = 0#2 := sliceOfMask (lo := 30) (len := 2) pinned (by
      decide)
  have h_opc : (encode x).extractLsb' 22 2 = 1#2 := sliceOfMask (lo := 22) (len := 2) pinned (by
      decide)
  change decode_ldapurb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl
      (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice
      (encode x) 12 9) (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2) _ = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, h_opc, h_size]
  unfold decode_ldapurb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl
  dsimp only
  refine (bind_dead _ _ _ (bumpState 4404 { s with regs := Register.SEE.set form.seeIndex s.regs })
      default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4405 (bumpState 4404 
      { s with regs := Register.SEE.set form.seeIndex s.regs })) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  have h31 := int_bne31 x.Rn.toNat
  simp (config := {decide := true}) only [h31, body, pure_bind, ↓reduceIte, Bool.false_eq_true,
      Bool.false_and, Bool.and_false, reduceCtorEq, BitVec.reduceAppend, BitVec.reduceBEq,
      Bool.true_and]
  refine (bind_dead _ _ _ (bumpsState [4404, 4405, 4406] 
      { s with regs := Register.SEE.set form.seeIndex s.regs }) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  simp only [Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, Bool.and_false,
      Bool.false_and, Bool.true_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte, pure_bind]; rfl

private theorem exec_eq : ExecEqM body prog := by
  intro x s hm
  exact ldapurLoad_run 8 32 false (by decide) (by decide) (by decide) x.Rn x.Rt (sign_extend x.imm9
      64) s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (prog x)) [4404, 4405, 4406]
    :=
  bti_eod_run decode_eq exec_eq
end LDAPURB

namespace LDAPURH


abbrev form : Form :=
    .«ldapurh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl»

structure Fields where
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 714#11 +++ x.imm9 +++ 0#2 +++ x.Rn +++ x.Rt

private theorem field_imm9 (x : Fields) : (encode x).extractLsb' 12 9 = x.imm9 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 9 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rn (x : Fields) : (encode x).extractLsb' 5 5 = x.Rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rt (x : Fields) : (encode x).extractLsb' 0 5 = x.Rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xFFE00C00#32 = 0x59400000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

noncomputable def body (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl 16 .MemOp_LOAD
      x.Rn.toNat (sign_extend x.imm9 64) false 32 false false x.Rt.toNat (x.Rn.toNat != 31) false
      false

def prog (x : Fields) : Prog := ldapurLoadProg 16 32 false x.Rn x.Rt (sign_extend x.imm9 64)

private theorem decode_eq : DecodeEq encode body form.seeIndex [4407, 4408, 4409] := by
  intro real _ x pc s ready
  have pinned : encode x &&& 0xFFE00C00#32 = 0x59400000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 3 < segments.length := by change 3 < 9; decide
  let arm := List.get segments[3] ⟨9, by change 9 < 28; decide⟩
  have winner : segments[3].find? (fun entry => entry.route.see == 557) = some arm := rfl
  have certificate : certifiedSegment catalog 3 0xFFE00C00#32 0x59400000#32 none 557 = true := by
      decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 3 segmentIndex none 557 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true ready) certificate
        winner
  rw [exactCall]
  have h_size : (encode x).extractLsb' 30 2 = 1#2 := sliceOfMask (lo := 30) (len := 2) pinned (by
      decide)
  have h_opc : (encode x).extractLsb' 22 2 = 1#2 := sliceOfMask (lo := 22) (len := 2) pinned (by
      decide)
  change decode_ldapurh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl
      (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice
      (encode x) 12 9) (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2) _ = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, h_opc, h_size]
  unfold decode_ldapurh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl
  dsimp only
  refine (bind_dead _ _ _ (bumpState 4407 { s with regs := Register.SEE.set form.seeIndex s.regs })
      default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4408 (bumpState 4407 
      { s with regs := Register.SEE.set form.seeIndex s.regs })) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  have h31 := int_bne31 x.Rn.toNat
  simp (config := {decide := true}) only [h31, body, pure_bind, ↓reduceIte, Bool.false_eq_true,
      Bool.false_and, Bool.and_false, reduceCtorEq, BitVec.reduceAppend, BitVec.reduceBEq,
      Bool.true_and]
  refine (bind_dead _ _ _ (bumpsState [4407, 4408, 4409] 
      { s with regs := Register.SEE.set form.seeIndex s.regs }) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  simp only [Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, Bool.and_false,
      Bool.false_and, Bool.true_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte, pure_bind]; rfl

private theorem exec_eq : ExecEqM body prog := by
  intro x s hm
  exact ldapurLoad_run 16 32 false (by decide) (by decide) (by decide) x.Rn x.Rt (sign_extend x.imm9
      64) s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (prog x)) [4407, 4408, 4409]
    :=
  bti_eod_run decode_eq exec_eq
end LDAPURH

namespace LDAPURSB


abbrev form : Form :=
    .«ldapursb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl»

structure Fields where
  opc0 : BitVec 1
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 51#9 +++ x.opc0 +++ 0#1 +++ x.imm9 +++ 0#2 +++ x.Rn +++ x.Rt

private theorem field_opc0 (x : Fields) : (encode x).extractLsb' 22 1 = x.opc0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_imm9 (x : Fields) : (encode x).extractLsb' 12 9 = x.imm9 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 9 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rn (x : Fields) : (encode x).extractLsb' 5 5 = x.Rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rt (x : Fields) : (encode x).extractLsb' 0 5 = x.Rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xFFA00C00#32 = 0x19800000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

def rsz (x : Fields) : Nat := if x.opc0 = 1#1 then 32 else 64

noncomputable def body (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl 8 .MemOp_LOAD
      x.Rn.toNat (sign_extend x.imm9 64) false (rsz x) false true x.Rt.toNat (x.Rn.toNat != 31)
      false false

def prog (x : Fields) : Prog := ldapurLoadProg 8 (rsz x) true x.Rn x.Rt (sign_extend x.imm9 64)

private theorem decode_eq : DecodeEq encode body form.seeIndex [4410, 4411, 4412] := by
  intro real _ x pc s ready
  have pinned : encode x &&& 0xFFA00C00#32 = 0x19800000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 3 < segments.length := by change 3 < 9; decide
  let arm := List.get segments[3] ⟨10, by change 10 < 28; decide⟩
  have winner : segments[3].find? (fun entry => entry.route.see == 558) = some arm := rfl
  have certificate : certifiedSegment catalog 3 0xFFA00C00#32 0x19800000#32 none 558 = true := by
      decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 3 segmentIndex none 558 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true ready) certificate
        winner
  rw [exactCall]
  have h_size : (encode x).extractLsb' 30 2 = 0#2 := sliceOfMask (lo := 30) (len := 2) pinned (by
      decide)
  have h_opc : (encode x).extractLsb' 22 2 = 1#1 +++ x.opc0 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  change decode_ldapursb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl
      (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice
      (encode x) 12 9) (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2) _ = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, h_opc, h_size]
  unfold decode_ldapursb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl
  dsimp only
  refine (bind_dead _ _ _ (bumpState 4410 { s with regs := Register.SEE.set form.seeIndex s.regs })
      default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4411 (bumpState 4410 
      { s with regs := Register.SEE.set form.seeIndex s.regs })) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  have h31 := int_bne31 x.Rn.toNat
  rcases hop : x.opc0.toNat with _ | _
  · have h0 : x.opc0 = 0#1 := by bv_omega
    unfold body rsz; rw [h0]
    have ha1 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (1#1 +++ 0#1) 1]) == 0#1) = false :=
        by decide
    have ha0 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (1#1 +++ 0#1) 0]) == 1#1) = false :=
        by decide
    simp (config := {decide := true}) only [ha1, ha0, h31, pure_bind, ↓reduceIte,
        Bool.false_eq_true, Bool.false_and, Bool.and_false, reduceCtorEq, BitVec.reduceAppend,
        BitVec.reduceBEq, Bool.true_and]
    refine (bind_dead _ _ _ (bumpsState [4410, 4411, 4412] 
        { s with regs := Register.SEE.set form.seeIndex s.regs }) default ?_ ?_).trans ?_
    · exact ⟨_, rfl⟩
    · intro _ _; rfl
    simp (config := {decide := true}) only [Sail.Int.toNatChecked, Int.natCast_nonneg,
        Int.toNat_natCast, Bool.and_false, Bool.false_and, Bool.true_and, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte, pure_bind]; rfl
  · have h1 : x.opc0 = 1#1 := by bv_omega
    unfold body rsz; rw [h1]
    have ha1 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (1#1 +++ 1#1) 1]) == 0#1) = false :=
        by decide
    have ha0 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (1#1 +++ 1#1) 0]) == 1#1) = true :=
        by decide
    simp (config := {decide := true}) only [ha1, ha0, h31, pure_bind, ↓reduceIte,
        Bool.false_eq_true, Bool.false_and, Bool.and_false, reduceCtorEq, BitVec.reduceAppend,
        BitVec.reduceBEq, Bool.true_and]
    refine (bind_dead _ _ _ (bumpsState [4410, 4411, 4412] 
        { s with regs := Register.SEE.set form.seeIndex s.regs }) default ?_ ?_).trans ?_
    · exact ⟨_, rfl⟩
    · intro _ _; rfl
    simp (config := {decide := true}) only [Sail.Int.toNatChecked, Int.natCast_nonneg,
        Int.toNat_natCast, Bool.and_false, Bool.false_and, Bool.true_and, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte, pure_bind]; rfl

private theorem exec_eq : ExecEqM body prog := by
  intro x s hm
  rcases hop : x.opc0.toNat with _ | _
  · have h0 : x.opc0 = 0#1 := by bv_omega
    simp only [body, prog, rsz, h0, reduceCtorEq, ↓reduceIte]
    exact ldapurLoad_run 8 64 true (by decide) (by decide) (by decide) x.Rn x.Rt (sign_extend x.imm9
        64) s hm
  · have h1 : x.opc0 = 1#1 := by bv_omega
    simp only [body, prog, rsz, h1, ↓reduceIte]
    exact ldapurLoad_run 8 32 true (by decide) (by decide) (by decide) x.Rn x.Rt (sign_extend x.imm9
        64) s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (prog x)) [4410, 4411, 4412]
    :=
  bti_eod_run decode_eq exec_eq
end LDAPURSB

namespace LDAPURSH


abbrev form : Form :=
    .«ldapursh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl»

structure Fields where
  opc0 : BitVec 1
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 179#9 +++ x.opc0 +++ 0#1 +++ x.imm9 +++ 0#2 +++ x.Rn +++ x.Rt

private theorem field_opc0 (x : Fields) : (encode x).extractLsb' 22 1 = x.opc0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_imm9 (x : Fields) : (encode x).extractLsb' 12 9 = x.imm9 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 9 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rn (x : Fields) : (encode x).extractLsb' 5 5 = x.Rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rt (x : Fields) : (encode x).extractLsb' 0 5 = x.Rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xFFA00C00#32 = 0x59800000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

def rsz (x : Fields) : Nat := if x.opc0 = 1#1 then 32 else 64

noncomputable def body (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl 16 .MemOp_LOAD
      x.Rn.toNat (sign_extend x.imm9 64) false (rsz x) false true x.Rt.toNat (x.Rn.toNat != 31)
      false false

def prog (x : Fields) : Prog := ldapurLoadProg 16 (rsz x) true x.Rn x.Rt (sign_extend x.imm9 64)

private theorem decode_eq : DecodeEq encode body form.seeIndex [4413, 4414, 4415] := by
  intro real _ x pc s ready
  have pinned : encode x &&& 0xFFA00C00#32 = 0x59800000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 3 < segments.length := by change 3 < 9; decide
  let arm := List.get segments[3] ⟨11, by change 11 < 28; decide⟩
  have winner : segments[3].find? (fun entry => entry.route.see == 559) = some arm := rfl
  have certificate : certifiedSegment catalog 3 0xFFA00C00#32 0x59800000#32 none 559 = true := by
      decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 3 segmentIndex none 559 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true ready) certificate
        winner
  rw [exactCall]
  have h_size : (encode x).extractLsb' 30 2 = 1#2 := sliceOfMask (lo := 30) (len := 2) pinned (by
      decide)
  have h_opc : (encode x).extractLsb' 22 2 = 1#1 +++ x.opc0 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  change decode_ldapursh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl
      (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice
      (encode x) 12 9) (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2) _ = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, h_opc, h_size]
  unfold decode_ldapursh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl
  dsimp only
  refine (bind_dead _ _ _ (bumpState 4413 { s with regs := Register.SEE.set form.seeIndex s.regs })
      default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4414 (bumpState 4413 
      { s with regs := Register.SEE.set form.seeIndex s.regs })) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  have h31 := int_bne31 x.Rn.toNat
  rcases hop : x.opc0.toNat with _ | _
  · have h0 : x.opc0 = 0#1 := by bv_omega
    unfold body rsz; rw [h0]
    have ha1 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (1#1 +++ 0#1) 1]) == 0#1) = false :=
        by decide
    have ha0 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (1#1 +++ 0#1) 0]) == 1#1) = false :=
        by decide
    simp (config := {decide := true}) only [ha1, ha0, h31, pure_bind, ↓reduceIte,
        Bool.false_eq_true, Bool.false_and, Bool.and_false, reduceCtorEq, BitVec.reduceAppend,
        BitVec.reduceBEq, Bool.true_and]
    refine (bind_dead _ _ _ (bumpsState [4413, 4414, 4415] 
        { s with regs := Register.SEE.set form.seeIndex s.regs }) default ?_ ?_).trans ?_
    · exact ⟨_, rfl⟩
    · intro _ _; rfl
    simp (config := {decide := true}) only [Sail.Int.toNatChecked, Int.natCast_nonneg,
        Int.toNat_natCast, Bool.and_false, Bool.false_and, Bool.true_and, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte, pure_bind]; rfl
  · have h1 : x.opc0 = 1#1 := by bv_omega
    unfold body rsz; rw [h1]
    have ha1 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (1#1 +++ 1#1) 1]) == 0#1) = false :=
        by decide
    have ha0 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (1#1 +++ 1#1) 0]) == 1#1) = true :=
        by decide
    simp (config := {decide := true}) only [ha1, ha0, h31, pure_bind, ↓reduceIte,
        Bool.false_eq_true, Bool.false_and, Bool.and_false, reduceCtorEq, BitVec.reduceAppend,
        BitVec.reduceBEq, Bool.true_and]
    refine (bind_dead _ _ _ (bumpsState [4413, 4414, 4415] 
        { s with regs := Register.SEE.set form.seeIndex s.regs }) default ?_ ?_).trans ?_
    · exact ⟨_, rfl⟩
    · intro _ _; rfl
    simp (config := {decide := true}) only [Sail.Int.toNatChecked, Int.natCast_nonneg,
        Int.toNat_natCast, Bool.and_false, Bool.false_and, Bool.true_and, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte, pure_bind]; rfl

private theorem exec_eq : ExecEqM body prog := by
  intro x s hm
  rcases hop : x.opc0.toNat with _ | _
  · have h0 : x.opc0 = 0#1 := by bv_omega
    simp only [body, prog, rsz, h0, reduceCtorEq, ↓reduceIte]
    exact ldapurLoad_run 16 64 true (by decide) (by decide) (by decide) x.Rn x.Rt (sign_extend
        x.imm9 64) s hm
  · have h1 : x.opc0 = 1#1 := by bv_omega
    simp only [body, prog, rsz, h1, ↓reduceIte]
    exact ldapurLoad_run 16 32 true (by decide) (by decide) (by decide) x.Rn x.Rt (sign_extend
        x.imm9 64) s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (prog x)) [4413, 4414, 4415]
    :=
  bti_eod_run decode_eq exec_eq
end LDAPURSH

namespace LDAPURSW


abbrev form : Form :=
    .«ldapursw_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl»

structure Fields where
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 1228#11 +++ x.imm9 +++ 0#2 +++ x.Rn +++ x.Rt

private theorem field_imm9 (x : Fields) : (encode x).extractLsb' 12 9 = x.imm9 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 9 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rn (x : Fields) : (encode x).extractLsb' 5 5 = x.Rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rt (x : Fields) : (encode x).extractLsb' 0 5 = x.Rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xFFE00C00#32 = 0x99800000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

noncomputable def body (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl 32 .MemOp_LOAD
      x.Rn.toNat (sign_extend x.imm9 64) false 64 false true x.Rt.toNat (x.Rn.toNat != 31) false
      false

def prog (x : Fields) : Prog := ldapurLoadProg 32 64 true x.Rn x.Rt (sign_extend x.imm9 64)

private theorem decode_eq : DecodeEq encode body form.seeIndex [4416, 4417, 4418] := by
  intro real _ x pc s ready
  have pinned : encode x &&& 0xFFE00C00#32 = 0x99800000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 3 < segments.length := by change 3 < 9; decide
  let arm := List.get segments[3] ⟨12, by change 12 < 28; decide⟩
  have winner : segments[3].find? (fun entry => entry.route.see == 560) = some arm := rfl
  have certificate : certifiedSegment catalog 3 0xFFE00C00#32 0x99800000#32 none 560 = true := by
      decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 3 segmentIndex none 560 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true ready) certificate
        winner
  rw [exactCall]
  have h_size : (encode x).extractLsb' 30 2 = 2#2 := sliceOfMask (lo := 30) (len := 2) pinned (by
      decide)
  have h_opc : (encode x).extractLsb' 22 2 = 2#2 := sliceOfMask (lo := 22) (len := 2) pinned (by
      decide)
  change decode_ldapursw_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl
      (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice
      (encode x) 12 9) (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2) _ = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, h_opc, h_size]
  unfold decode_ldapursw_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl
  dsimp only
  refine (bind_dead _ _ _ (bumpState 4416 { s with regs := Register.SEE.set form.seeIndex s.regs })
      default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4417 (bumpState 4416 
      { s with regs := Register.SEE.set form.seeIndex s.regs })) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  have h31 := int_bne31 x.Rn.toNat
  simp (config := {decide := true}) only [h31, body, pure_bind, ↓reduceIte, Bool.false_eq_true,
      Bool.false_and, Bool.and_false, reduceCtorEq, BitVec.reduceAppend, BitVec.reduceBEq,
      Bool.true_and]
  refine (bind_dead _ _ _ (bumpsState [4416, 4417, 4418] 
      { s with regs := Register.SEE.set form.seeIndex s.regs }) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  simp only [Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, Bool.and_false,
      Bool.false_and, Bool.true_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte, pure_bind]; rfl

private theorem exec_eq : ExecEqM body prog := by
  intro x s hm
  exact ldapurLoad_run 32 64 true (by decide) (by decide) (by decide) x.Rn x.Rt (sign_extend x.imm9
      64) s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (prog x)) [4416, 4417, 4418]
    :=
  bti_eod_run decode_eq exec_eq
end LDAPURSW

namespace STLUR


abbrev form : Form :=
    .«stlur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl»

structure Fields where
  sf : BitVec 1
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 1#1 +++ x.sf +++ 200#9 +++ x.imm9 +++ 0#2 +++ x.Rn +++ x.Rt

private theorem field_sf (x : Fields) : (encode x).extractLsb' 30 1 = x.sf := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_imm9 (x : Fields) : (encode x).extractLsb' 12 9 = x.imm9 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 9 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rn (x : Fields) : (encode x).extractLsb' 5 5 = x.Rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rt (x : Fields) : (encode x).extractLsb' 0 5 = x.Rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xBFE00C00#32 = 0x99000000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

def dsz (x : Fields) : Nat := if x.sf = 1#1 then 64 else 32

noncomputable def body (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl (dsz x) .MemOp_STORE
      x.Rn.toNat (sign_extend x.imm9 64) false (dsz x) false false x.Rt.toNat (x.Rn.toNat != 31)
      false false

def prog (x : Fields) : Prog := stlurStoreProg (dsz x) x.Rn x.Rt (sign_extend x.imm9 64)

private theorem decode_eq : DecodeEq encode body form.seeIndex [4419, 4420, 4421] := by
  intro real _ x pc s ready
  have pinned : encode x &&& 0xBFE00C00#32 = 0x99000000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 3 < segments.length := by change 3 < 9; decide
  let arm := List.get segments[3] ⟨13, by change 13 < 28; decide⟩
  have winner : segments[3].find? (fun entry => entry.route.see == 561) = some arm := rfl
  have certificate : certifiedSegment catalog 3 0xBFE00C00#32 0x99000000#32 none 561 = true := by
      decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 3 segmentIndex none 561 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true ready) certificate
        winner
  rw [exactCall]
  have h_size : (encode x).extractLsb' 30 2 = 1#1 +++ x.sf := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have h_opc : (encode x).extractLsb' 22 2 = 0#2 := sliceOfMask (lo := 22) (len := 2) pinned (by
      decide)
  change decode_stlur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl
      (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice
      (encode x) 12 9) (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2) _ = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, h_opc, h_size]
  unfold decode_stlur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl
  dsimp only
  refine (bind_dead _ _ _ (bumpState 4419 { s with regs := Register.SEE.set form.seeIndex s.regs })
      default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4420 (bumpState 4419 
      { s with regs := Register.SEE.set form.seeIndex s.regs })) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  have h31 := int_bne31 x.Rn.toNat
  rcases hsf : x.sf.toNat with _ | _
  · have h0 : x.sf = 0#1 := by bv_omega
    unfold body dsz; rw [h0]
    have ha1 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (1#1 +++ 0#1) 1]) == 0#1) = false :=
        by decide
    have ha0 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (1#1 +++ 0#1) 0]) == 1#1) = false :=
        by decide
    simp (config := {decide := true}) only [ha1, ha0, h31, pure_bind, ↓reduceIte,
        Bool.false_eq_true, Bool.false_and, Bool.and_false, reduceCtorEq, BitVec.reduceAppend,
        BitVec.reduceBEq, Bool.true_and]
    refine (bind_dead _ _ _ (bumpsState [4419, 4420, 4421] 
        { s with regs := Register.SEE.set form.seeIndex s.regs }) default ?_ ?_).trans ?_
    · exact ⟨_, rfl⟩
    · intro _ _; rfl
    simp (config := {decide := true}) only [Sail.Int.toNatChecked, Int.natCast_nonneg,
        Int.toNat_natCast, Bool.and_false, Bool.false_and, Bool.true_and, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte, pure_bind]; rfl
  · have h1 : x.sf = 1#1 := by bv_omega
    unfold body dsz; rw [h1]
    have ha1 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (1#1 +++ 1#1) 1]) == 0#1) = false :=
        by decide
    have ha0 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (1#1 +++ 1#1) 0]) == 1#1) = true :=
        by decide
    simp (config := {decide := true}) only [ha1, ha0, h31, pure_bind, ↓reduceIte,
        Bool.false_eq_true, Bool.false_and, Bool.and_false, reduceCtorEq, BitVec.reduceAppend,
        BitVec.reduceBEq, Bool.true_and]
    refine (bind_dead _ _ _ (bumpsState [4419, 4420, 4421] 
        { s with regs := Register.SEE.set form.seeIndex s.regs }) default ?_ ?_).trans ?_
    · exact ⟨_, rfl⟩
    · intro _ _; rfl
    simp (config := {decide := true}) only [Sail.Int.toNatChecked, Int.natCast_nonneg,
        Int.toNat_natCast, Bool.and_false, Bool.false_and, Bool.true_and, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte, pure_bind]; rfl

private theorem exec_eq : ExecEqM body prog := by
  intro x s hm
  rcases hsf : x.sf.toNat with _ | _
  · have h0 : x.sf = 0#1 := by bv_omega
    simp only [body, prog, dsz, h0, reduceCtorEq, ↓reduceIte]
    exact stlurStore_run 32 (by decide) 32 x.Rn x.Rt (sign_extend x.imm9 64) s hm
  · have h1 : x.sf = 1#1 := by bv_omega
    simp only [body, prog, dsz, h1, ↓reduceIte]
    exact stlurStore_run 64 (by decide) 64 x.Rn x.Rt (sign_extend x.imm9 64) s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (prog x)) [4419, 4420, 4421]
    :=
  bti_eod_run decode_eq exec_eq
end STLUR

namespace STLURB


abbrev form : Form := .«stlurb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl»

structure Fields where
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 200#11 +++ x.imm9 +++ 0#2 +++ x.Rn +++ x.Rt

private theorem field_imm9 (x : Fields) : (encode x).extractLsb' 12 9 = x.imm9 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 9 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rn (x : Fields) : (encode x).extractLsb' 5 5 = x.Rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rt (x : Fields) : (encode x).extractLsb' 0 5 = x.Rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xFFE00C00#32 = 0x19000000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

noncomputable def body (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl 8 .MemOp_STORE
      x.Rn.toNat (sign_extend x.imm9 64) false 32 false false x.Rt.toNat (x.Rn.toNat != 31) false
      false

def prog (x : Fields) : Prog := stlurStoreProg 8 x.Rn x.Rt (sign_extend x.imm9 64)

private theorem decode_eq : DecodeEq encode body form.seeIndex [4422, 4423, 4424] := by
  intro real _ x pc s ready
  have pinned : encode x &&& 0xFFE00C00#32 = 0x19000000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 3 < segments.length := by change 3 < 9; decide
  let arm := List.get segments[3] ⟨14, by change 14 < 28; decide⟩
  have winner : segments[3].find? (fun entry => entry.route.see == 562) = some arm := rfl
  have certificate : certifiedSegment catalog 3 0xFFE00C00#32 0x19000000#32 none 562 = true := by
      decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 3 segmentIndex none 562 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true ready) certificate
        winner
  rw [exactCall]
  have h_size : (encode x).extractLsb' 30 2 = 0#2 := sliceOfMask (lo := 30) (len := 2) pinned (by
      decide)
  have h_opc : (encode x).extractLsb' 22 2 = 0#2 := sliceOfMask (lo := 22) (len := 2) pinned (by
      decide)
  change decode_stlurb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl
      (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice
      (encode x) 12 9) (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2) _ = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, h_opc, h_size]
  unfold decode_stlurb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl
  dsimp only
  refine (bind_dead _ _ _ (bumpState 4422 { s with regs := Register.SEE.set form.seeIndex s.regs })
      default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4423 (bumpState 4422 
      { s with regs := Register.SEE.set form.seeIndex s.regs })) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  have h31 := int_bne31 x.Rn.toNat
  simp (config := {decide := true}) only [h31, body, pure_bind, ↓reduceIte, Bool.false_eq_true,
      Bool.false_and, Bool.and_false, reduceCtorEq, BitVec.reduceAppend, BitVec.reduceBEq,
      Bool.true_and]
  refine (bind_dead _ _ _ (bumpsState [4422, 4423, 4424] 
      { s with regs := Register.SEE.set form.seeIndex s.regs }) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  simp only [Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, Bool.and_false,
      Bool.false_and, Bool.true_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte, pure_bind]; rfl

private theorem exec_eq : ExecEqM body prog := by
  intro x s hm
  exact stlurStore_run 8 (by decide) 32 x.Rn x.Rt (sign_extend x.imm9 64) s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (prog x)) [4422, 4423, 4424]
    :=
  bti_eod_run decode_eq exec_eq
end STLURB

namespace STLURH


abbrev form : Form := .«stlurh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl»

structure Fields where
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 712#11 +++ x.imm9 +++ 0#2 +++ x.Rn +++ x.Rt

private theorem field_imm9 (x : Fields) : (encode x).extractLsb' 12 9 = x.imm9 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 9 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rn (x : Fields) : (encode x).extractLsb' 5 5 = x.Rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rt (x : Fields) : (encode x).extractLsb' 0 5 = x.Rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xFFE00C00#32 = 0x59000000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

noncomputable def body (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl 16 .MemOp_STORE
      x.Rn.toNat (sign_extend x.imm9 64) false 32 false false x.Rt.toNat (x.Rn.toNat != 31) false
      false

def prog (x : Fields) : Prog := stlurStoreProg 16 x.Rn x.Rt (sign_extend x.imm9 64)

private theorem decode_eq : DecodeEq encode body form.seeIndex [4425, 4426, 4427] := by
  intro real _ x pc s ready
  have pinned : encode x &&& 0xFFE00C00#32 = 0x59000000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 3 < segments.length := by change 3 < 9; decide
  let arm := List.get segments[3] ⟨15, by change 15 < 28; decide⟩
  have winner : segments[3].find? (fun entry => entry.route.see == 563) = some arm := rfl
  have certificate : certifiedSegment catalog 3 0xFFE00C00#32 0x59000000#32 none 563 = true := by
      decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 3 segmentIndex none 563 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true ready) certificate
        winner
  rw [exactCall]
  have h_size : (encode x).extractLsb' 30 2 = 1#2 := sliceOfMask (lo := 30) (len := 2) pinned (by
      decide)
  have h_opc : (encode x).extractLsb' 22 2 = 0#2 := sliceOfMask (lo := 22) (len := 2) pinned (by
      decide)
  change decode_stlurh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl
      (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice
      (encode x) 12 9) (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2) _ = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, h_opc, h_size]
  unfold decode_stlurh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl
  dsimp only
  refine (bind_dead _ _ _ (bumpState 4425 { s with regs := Register.SEE.set form.seeIndex s.regs })
      default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4426 (bumpState 4425 
      { s with regs := Register.SEE.set form.seeIndex s.regs })) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  have h31 := int_bne31 x.Rn.toNat
  simp (config := {decide := true}) only [h31, body, pure_bind, ↓reduceIte, Bool.false_eq_true,
      Bool.false_and, Bool.and_false, reduceCtorEq, BitVec.reduceAppend, BitVec.reduceBEq,
      Bool.true_and]
  refine (bind_dead _ _ _ (bumpsState [4425, 4426, 4427] 
      { s with regs := Register.SEE.set form.seeIndex s.regs }) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  simp only [Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, Bool.and_false,
      Bool.false_and, Bool.true_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte, pure_bind]; rfl

private theorem exec_eq : ExecEqM body prog := by
  intro x s hm
  exact stlurStore_run 16 (by decide) 32 x.Rn x.Rt (sign_extend x.imm9 64) s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (prog x)) [4425, 4426, 4427]
    :=
  bti_eod_run decode_eq exec_eq
end STLURH

end IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedB
