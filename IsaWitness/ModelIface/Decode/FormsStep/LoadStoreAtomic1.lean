/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomicKit

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.BtiStep IsaWitness.Std.MemStep
open IsaWitness.Std.Mem
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.LdstRouting IsaWitness.ModelIface.Decode.LdstSegments
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedKit
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomicKit
open IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Atomic.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts
open IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts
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
  [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Atomic.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]
  [IsaWitness.ModelIface.ModelFacts.Add.LoadStoreKits.Facts]

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic1

namespace CAS

abbrev form : Form := .«cas_aarch64_instrs_memory_atomicops_cas_single»

structure Fields where
  sf : BitVec 1
  L : BitVec 1
  Rs : BitVec 5
  o0 : BitVec 1
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 1#1 +++ x.sf +++ 17#7 +++ x.L +++ 1#1 +++ x.Rs +++ x.o0 +++
    31#5 +++ x.Rn +++ x.Rt

def dsz (x : Fields) : Nat := if x.sf = 1#1 then 64 else 32

noncomputable def rawBody (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_atomicops_cas_single ((x.L == 1#1) && (x.Rs != 31#5))
      (dsz x) x.Rn.toNat (dsz x) (x.o0 == 1#1) x.Rs.toNat x.Rt.toNat (x.Rn.toNat != 31)

noncomputable def body (x : Fields) : SailM Unit :=
  featGuard .FEAT_LSE (rawBody x) (sailThrow (.Error_Undefined ()))

def prog (x : Fields) : Prog := featGuardProg .FEAT_LSE (casSingleProg
    ((x.L == 1#1) && (x.Rs != 31#5)) (x.o0 == 1#1)
    (dsz x) (dsz x) x.Rn x.Rs x.Rt)

private theorem field_sf (x : Fields) : (encode x).extractLsb' 30 1 = x.sf := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_L (x : Fields) : (encode x).extractLsb' 22 1 = x.L := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rs (x : Fields) : (encode x).extractLsb' 16 5 = x.Rs := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_o0 (x : Fields) : (encode x).extractLsb' 15 1 = x.o0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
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
  show encode x &&& 0xBFA07C00#32 = 0x88A07C00#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decode_eq : RangedDecodeEq encode body form [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& 0xBFA07C00#32 = 0x88A07C00#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 0 < segments.length := by change 0 < 9; decide
  let arm := List.get segments[0] ⟨0, by change 0 < 36; decide⟩
  have winner : segments[0].find? (fun entry => entry.route.see == 113) = some arm := rfl
  have certificate : certifiedSegment catalog 0 0xBFA07C00#32 0x88A07C00#32 none 113 = true := by
      decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 0 segmentIndex none 113 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true (ready_see form s
        ready)) certificate winner
  rw [exactCall]
  simp only [bumpsState, List.foldl]
  have h_size : (encode x).extractLsb' 30 2 = 1#1 +++ x.sf := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  change decode_cas_aarch64_instrs_memory_atomicops_cas_single (Sail.BitVec.slice (encode x) 0 5)
      (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 15 1) (Sail.BitVec.slice
      (encode x) 16 5) (Sail.BitVec.slice (encode x) 22 1) (Sail.BitVec.slice (encode x) 30 2) _ = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_o0, field_Rs, field_L, h_size]
  let st := { s with regs := Register.SEE.set form.seeIndex s.regs }
  change decode_cas_aarch64_instrs_memory_atomicops_cas_single _ _ _ _ _ _ st = EStateM.bind
      (__ArmCertEndOfDecode ()) (fun _ => body x) st
  unfold body
  rw [← move_after_end .FEAT_LSE st _ _ ready.aarch64 ready.aa64el0]
  cases hf : featureAt st.regs .FEAT_LSE
  · simp only [decode_cas_aarch64_instrs_memory_atomicops_cas_single, HaveAtomicExt, feature_run,
      bind, EStateM.bind, hf, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  · have h31 := int_bne31 x.Rn.toNat
    rcases hsf : x.sf.toNat with _ | _
    · have h0 : x.sf = 0#1 := by bv_omega
      simp only [decode_cas_aarch64_instrs_memory_atomicops_cas_single, HaveAtomicExt, feature_run,
          bind, EStateM.bind, hf, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, rawBody, dsz, h0, h31, Sail.Int.toNatChecked, Int.natCast_nonneg,
            Int.toNat_natCast]; rfl
    · have h1 : x.sf = 1#1 := by bv_omega
      simp only [decode_cas_aarch64_instrs_memory_atomicops_cas_single, HaveAtomicExt, feature_run,
          bind, EStateM.bind, hf, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, rawBody, dsz, h1, h31, Sail.Int.toNatChecked, Int.natCast_nonneg,
            Int.toNat_natCast]; rfl

private theorem exec_eq : ExecEqM body prog := by
  intro x s hm
  refine featGuard_run .FEAT_LSE (rawBody x) _ s ?_
  rcases hsf : x.sf.toNat with _ | _
  · have h0 : x.sf = 0#1 := by bv_omega
    simp only [rawBody, dsz, h0, reduceCtorEq, ↓reduceIte]
    exact casSingle_run _ _ 32 32 (by decide) (by decide) (by decide) x.Rn x.Rs x.Rt s hm
  · have h1 : x.sf = 1#1 := by bv_omega
    simp only [rawBody, dsz, h1, ↓reduceIte]
    exact casSingle_run _ _ 64 64 (by decide) (by decide) (by decide) x.Rn x.Rs x.Rt s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (prog x)) [] :=
  ranged_bti_eod_run decode_eq exec_eq
end CAS

namespace CASB


abbrev form : Form := .«casb_aarch64_instrs_memory_atomicops_cas_single»

structure Fields where
  L : BitVec 1
  Rs : BitVec 5
  o0 : BitVec 1
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 17#9 +++ x.L +++ 1#1 +++ x.Rs +++ x.o0 +++ 31#5 +++ x.Rn +++
    x.Rt

private theorem field_L (x : Fields) : (encode x).extractLsb' 22 1 = x.L := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rs (x : Fields) : (encode x).extractLsb' 16 5 = x.Rs := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_o0 (x : Fields) : (encode x).extractLsb' 15 1 = x.o0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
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
  show encode x &&& 0xFFA07C00#32 = 0x08A07C00#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

noncomputable def rawBody (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_atomicops_cas_single ((x.L == 1#1) && (x.Rs != 31#5))
      8 x.Rn.toNat 32 (x.o0 == 1#1) x.Rs.toNat x.Rt.toNat (x.Rn.toNat != 31)

noncomputable def body (x : Fields) : SailM Unit :=
  featGuard .FEAT_LSE (rawBody x) (sailThrow (.Error_Undefined ()))

def prog (x : Fields) : Prog := featGuardProg .FEAT_LSE (casSingleProg
    ((x.L == 1#1) && (x.Rs != 31#5)) (x.o0 == 1#1) 8 32 x.Rn x.Rs x.Rt)

private theorem decode_eq : RangedDecodeEq encode body form [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& 0xFFA07C00#32 = 0x08A07C00#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 0 < segments.length := by change 0 < 9; decide
  let arm := List.get segments[0] ⟨1, by change 1 < 36; decide⟩
  have winner : segments[0].find? (fun entry => entry.route.see == 114) = some arm := rfl
  have certificate : certifiedSegment catalog 0 0xFFA07C00#32 0x08A07C00#32 none 114 = true := by
      decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 0 segmentIndex none 114 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true (ready_see form s
        ready)) certificate winner
  rw [exactCall]
  simp only [bumpsState, List.foldl]
  have h_size : (encode x).extractLsb' 30 2 = 0#2 := sliceOfMask (lo := 30) (len := 2) pinned (by
      decide)
  change decode_casb_aarch64_instrs_memory_atomicops_cas_single (Sail.BitVec.slice (encode x) 0 5)
      (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 15 1) (Sail.BitVec.slice
      (encode x) 16 5) (Sail.BitVec.slice (encode x) 22 1) (Sail.BitVec.slice (encode x) 30 2) _ = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_o0, field_Rs, field_L, h_size]
  let st := { s with regs := Register.SEE.set form.seeIndex s.regs }
  change decode_casb_aarch64_instrs_memory_atomicops_cas_single _ _ _ _ _ _ st = EStateM.bind
      (__ArmCertEndOfDecode ()) (fun _ => body x) st
  unfold body
  rw [← move_after_end .FEAT_LSE st _ _ ready.aarch64 ready.aa64el0]
  cases hf : featureAt st.regs .FEAT_LSE
  · simp only [decode_casb_aarch64_instrs_memory_atomicops_cas_single, HaveAtomicExt, feature_run,
      bind, EStateM.bind, hf, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  · have h31 := int_bne31 x.Rn.toNat
    simp only [decode_casb_aarch64_instrs_memory_atomicops_cas_single, HaveAtomicExt, feature_run,
        bind, EStateM.bind, hf, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, rawBody, h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast]; rfl

private theorem exec_eq : ExecEqM body prog := by
  intro x s hm
  refine featGuard_run .FEAT_LSE (rawBody x) _ s ?_
  exact casSingle_run _ _ 8 32 (by decide) (by decide) (by decide) x.Rn x.Rs x.Rt s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (prog x)) [] :=
  ranged_bti_eod_run decode_eq exec_eq
end CASB

namespace CASH


abbrev form : Form := .«cash_aarch64_instrs_memory_atomicops_cas_single»

structure Fields where
  L : BitVec 1
  Rs : BitVec 5
  o0 : BitVec 1
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 145#9 +++ x.L +++ 1#1 +++ x.Rs +++ x.o0 +++ 31#5 +++ x.Rn +++
    x.Rt

private theorem field_L (x : Fields) : (encode x).extractLsb' 22 1 = x.L := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rs (x : Fields) : (encode x).extractLsb' 16 5 = x.Rs := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_o0 (x : Fields) : (encode x).extractLsb' 15 1 = x.o0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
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
  show encode x &&& 0xFFA07C00#32 = 0x48A07C00#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

noncomputable def rawBody (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_atomicops_cas_single ((x.L == 1#1) && (x.Rs != 31#5))
      16 x.Rn.toNat 32 (x.o0 == 1#1) x.Rs.toNat x.Rt.toNat (x.Rn.toNat != 31)

noncomputable def body (x : Fields) : SailM Unit :=
  featGuard .FEAT_LSE (rawBody x) (sailThrow (.Error_Undefined ()))

def prog (x : Fields) : Prog := featGuardProg .FEAT_LSE (casSingleProg
    ((x.L == 1#1) && (x.Rs != 31#5)) (x.o0 == 1#1) 16 32 x.Rn x.Rs x.Rt)

private theorem decode_eq : RangedDecodeEq encode body form [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& 0xFFA07C00#32 = 0x48A07C00#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 0 < segments.length := by change 0 < 9; decide
  let arm := List.get segments[0] ⟨2, by change 2 < 36; decide⟩
  have winner : segments[0].find? (fun entry => entry.route.see == 115) = some arm := rfl
  have certificate : certifiedSegment catalog 0 0xFFA07C00#32 0x48A07C00#32 none 115 = true := by
      decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 0 segmentIndex none 115 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true (ready_see form s
        ready)) certificate winner
  rw [exactCall]
  simp only [bumpsState, List.foldl]
  have h_size : (encode x).extractLsb' 30 2 = 1#2 := sliceOfMask (lo := 30) (len := 2) pinned (by
      decide)
  change decode_cash_aarch64_instrs_memory_atomicops_cas_single (Sail.BitVec.slice (encode x) 0 5)
      (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 15 1) (Sail.BitVec.slice
      (encode x) 16 5) (Sail.BitVec.slice (encode x) 22 1) (Sail.BitVec.slice (encode x) 30 2) _ = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_o0, field_Rs, field_L, h_size]
  let st := { s with regs := Register.SEE.set form.seeIndex s.regs }
  change decode_cash_aarch64_instrs_memory_atomicops_cas_single _ _ _ _ _ _ st = EStateM.bind
      (__ArmCertEndOfDecode ()) (fun _ => body x) st
  unfold body
  rw [← move_after_end .FEAT_LSE st _ _ ready.aarch64 ready.aa64el0]
  cases hf : featureAt st.regs .FEAT_LSE
  · simp only [decode_cash_aarch64_instrs_memory_atomicops_cas_single, HaveAtomicExt, feature_run,
      bind, EStateM.bind, hf, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  · have h31 := int_bne31 x.Rn.toNat
    simp only [decode_cash_aarch64_instrs_memory_atomicops_cas_single, HaveAtomicExt, feature_run,
        bind, EStateM.bind, hf, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, rawBody, h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast]; rfl

private theorem exec_eq : ExecEqM body prog := by
  intro x s hm
  refine featGuard_run .FEAT_LSE (rawBody x) _ s ?_
  exact casSingle_run _ _ 16 32 (by decide) (by decide) (by decide) x.Rn x.Rs x.Rt s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (prog x)) [] :=
  ranged_bti_eod_run decode_eq exec_eq
end CASH

namespace SWP

abbrev form : Form := .«swp_aarch64_instrs_memory_atomicops_swp»

structure Fields where
  sf : BitVec 1
  A : BitVec 1
  R : BitVec 1
  Rs : BitVec 5
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 1#1 +++ x.sf +++ 56#6 +++ x.A +++ x.R +++ 1#1 +++ x.Rs +++
    32#6 +++ x.Rn +++ x.Rt

def dsz (x : Fields) : Nat := if x.sf = 1#1 then 64 else 32

noncomputable def rawBody (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_atomicops_swp ((x.A == 1#1) && (x.Rt != 31#5)) (dsz x) x.Rn.toNat
      (dsz x) (x.R == 1#1) x.Rs.toNat x.Rt.toNat (x.Rn.toNat != 31)

noncomputable def body (x : Fields) : SailM Unit :=
  featGuard .FEAT_LSE (rawBody x) (sailThrow (.Error_Undefined ()))

def prog (x : Fields) : Prog := featGuardProg .FEAT_LSE (swpSingleProg ((x.A == 1#1) && (x.Rt !=
    31#5)) (x.R == 1#1) (dsz x) (dsz x) x.Rn x.Rs x.Rt)

private theorem field_sf (x : Fields) : (encode x).extractLsb' 30 1 = x.sf := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_A (x : Fields) : (encode x).extractLsb' 23 1 = x.A := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_R (x : Fields) : (encode x).extractLsb' 22 1 = x.R := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rs (x : Fields) : (encode x).extractLsb' 16 5 = x.Rs := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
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
  show encode x &&& 0xBF20FC00#32 = 0xB8208000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decode_eq : RangedDecodeEq encode body form [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& 0xBF20FC00#32 = 0xB8208000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 8 < segments.length := by change 8 < 9; decide
  let arm := List.get segments[8] ⟨7, by change 7 < 11; decide⟩
  have winner : segments[8].find? (fun entry => entry.route.see == 1000) = some arm := rfl
  have certificate : certifiedSegment catalog 8 0xBF20FC00#32 0xB8208000#32 none 1000 = true := by
      decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 8 segmentIndex none 1000 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true (ready_see form s
        ready)) certificate winner
  rw [exactCall]
  simp only [bumpsState, List.foldl]
  have h_size : (encode x).extractLsb' 30 2 = 1#1 +++ x.sf := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  change decode_swp_aarch64_instrs_memory_atomicops_swp (Sail.BitVec.slice (encode x) 0 5)
      (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice
      (encode x) 22 1) (Sail.BitVec.slice (encode x) 23 1) (Sail.BitVec.slice (encode x) 30 2) _ = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_Rs, field_R, field_A, h_size]
  let st := { s with regs := Register.SEE.set form.seeIndex s.regs }
  change decode_swp_aarch64_instrs_memory_atomicops_swp _ _ _ _ _ _ st = EStateM.bind
      (__ArmCertEndOfDecode ()) (fun _ => body x) st
  unfold body
  rw [← move_after_end .FEAT_LSE st _ _ ready.aarch64 ready.aa64el0]
  cases hf : featureAt st.regs .FEAT_LSE
  · simp only [decode_swp_aarch64_instrs_memory_atomicops_swp, HaveAtomicExt, feature_run, bind,
      EStateM.bind, hf, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  · have h31 := int_bne31 x.Rn.toNat
    rcases hsf : x.sf.toNat with _ | _
    · have h0 : x.sf = 0#1 := by bv_omega
      simp only [decode_swp_aarch64_instrs_memory_atomicops_swp, HaveAtomicExt, feature_run, bind,
          EStateM.bind, hf, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, rawBody, dsz, h0, h31, Sail.Int.toNatChecked, Int.natCast_nonneg,
            Int.toNat_natCast]; rfl
    · have h1 : x.sf = 1#1 := by bv_omega
      simp only [decode_swp_aarch64_instrs_memory_atomicops_swp, HaveAtomicExt, feature_run, bind,
          EStateM.bind, hf, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, rawBody, dsz, h1, h31, Sail.Int.toNatChecked, Int.natCast_nonneg,
            Int.toNat_natCast]; rfl

private theorem exec_eq : ExecEqM body prog := by
  intro x s hm
  refine featGuard_run .FEAT_LSE (rawBody x) _ s ?_
  rcases hsf : x.sf.toNat with _ | _
  · have h0 : x.sf = 0#1 := by bv_omega
    simp only [rawBody, dsz, h0, reduceCtorEq, ↓reduceIte]
    exact swpSingle_run _ _ 32 32 (by decide) (by decide) (by decide) x.Rn x.Rs x.Rt s hm
  · have h1 : x.sf = 1#1 := by bv_omega
    simp only [rawBody, dsz, h1, ↓reduceIte]
    exact swpSingle_run _ _ 64 64 (by decide) (by decide) (by decide) x.Rn x.Rs x.Rt s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (prog x)) [] :=
  ranged_bti_eod_run decode_eq exec_eq
end SWP

namespace SWPB


abbrev form : Form := .«swpb_aarch64_instrs_memory_atomicops_swp»

structure Fields where
  A : BitVec 1
  R : BitVec 1
  Rs : BitVec 5
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 56#8 +++ x.A +++ x.R +++ 1#1 +++ x.Rs +++ 32#6 +++ x.Rn +++
    x.Rt

private theorem field_A (x : Fields) : (encode x).extractLsb' 23 1 = x.A := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_R (x : Fields) : (encode x).extractLsb' 22 1 = x.R := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rs (x : Fields) : (encode x).extractLsb' 16 5 = x.Rs := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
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
  show encode x &&& 0xFF20FC00#32 = 0x38208000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

noncomputable def rawBody (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_atomicops_swp ((x.A == 1#1) && (x.Rt != 31#5)) 8 x.Rn.toNat 32 (x.R
      == 1#1) x.Rs.toNat x.Rt.toNat (x.Rn.toNat != 31)

noncomputable def body (x : Fields) : SailM Unit :=
  featGuard .FEAT_LSE (rawBody x) (sailThrow (.Error_Undefined ()))

def prog (x : Fields) : Prog := featGuardProg .FEAT_LSE (swpSingleProg ((x.A == 1#1) && (x.Rt !=
    31#5)) (x.R == 1#1) 8 32 x.Rn x.Rs x.Rt)

private theorem decode_eq : RangedDecodeEq encode body form [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& 0xFF20FC00#32 = 0x38208000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 8 < segments.length := by change 8 < 9; decide
  let arm := List.get segments[8] ⟨8, by change 8 < 11; decide⟩
  have winner : segments[8].find? (fun entry => entry.route.see == 1001) = some arm := rfl
  have certificate : certifiedSegment catalog 8 0xFF20FC00#32 0x38208000#32 none 1001 = true := by
      decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 8 segmentIndex none 1001 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true (ready_see form s
        ready)) certificate winner
  rw [exactCall]
  simp only [bumpsState, List.foldl]
  have h_size : (encode x).extractLsb' 30 2 = 0#2 := sliceOfMask (lo := 30) (len := 2) pinned (by
      decide)
  change decode_swpb_aarch64_instrs_memory_atomicops_swp (Sail.BitVec.slice (encode x) 0 5)
      (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice
      (encode x) 22 1) (Sail.BitVec.slice (encode x) 23 1) (Sail.BitVec.slice (encode x) 30 2) _ = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_Rs, field_R, field_A, h_size]
  let st := { s with regs := Register.SEE.set form.seeIndex s.regs }
  change decode_swpb_aarch64_instrs_memory_atomicops_swp _ _ _ _ _ _ st = EStateM.bind
      (__ArmCertEndOfDecode ()) (fun _ => body x) st
  unfold body
  rw [← move_after_end .FEAT_LSE st _ _ ready.aarch64 ready.aa64el0]
  cases hf : featureAt st.regs .FEAT_LSE
  · simp only [decode_swpb_aarch64_instrs_memory_atomicops_swp, HaveAtomicExt, feature_run, bind,
      EStateM.bind, hf, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  · have h31 := int_bne31 x.Rn.toNat
    simp only [decode_swpb_aarch64_instrs_memory_atomicops_swp, HaveAtomicExt, feature_run, bind,
        EStateM.bind, hf, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, rawBody, h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast]; rfl

private theorem exec_eq : ExecEqM body prog := by
  intro x s hm
  refine featGuard_run .FEAT_LSE (rawBody x) _ s ?_
  exact swpSingle_run _ _ 8 32 (by decide) (by decide) (by decide) x.Rn x.Rs x.Rt s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (prog x)) [] :=
  ranged_bti_eod_run decode_eq exec_eq
end SWPB

namespace SWPH


abbrev form : Form := .«swph_aarch64_instrs_memory_atomicops_swp»

structure Fields where
  A : BitVec 1
  R : BitVec 1
  Rs : BitVec 5
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 120#8 +++ x.A +++ x.R +++ 1#1 +++ x.Rs +++ 32#6 +++ x.Rn +++
    x.Rt

private theorem field_A (x : Fields) : (encode x).extractLsb' 23 1 = x.A := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_R (x : Fields) : (encode x).extractLsb' 22 1 = x.R := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rs (x : Fields) : (encode x).extractLsb' 16 5 = x.Rs := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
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
  show encode x &&& 0xFF20FC00#32 = 0x78208000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

noncomputable def rawBody (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_atomicops_swp ((x.A == 1#1) && (x.Rt != 31#5)) 16 x.Rn.toNat 32 (x.R
      == 1#1) x.Rs.toNat x.Rt.toNat (x.Rn.toNat != 31)

noncomputable def body (x : Fields) : SailM Unit :=
  featGuard .FEAT_LSE (rawBody x) (sailThrow (.Error_Undefined ()))

def prog (x : Fields) : Prog := featGuardProg .FEAT_LSE (swpSingleProg ((x.A == 1#1) && (x.Rt !=
    31#5)) (x.R == 1#1) 16 32 x.Rn x.Rs x.Rt)

private theorem decode_eq : RangedDecodeEq encode body form [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& 0xFF20FC00#32 = 0x78208000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 8 < segments.length := by change 8 < 9; decide
  let arm := List.get segments[8] ⟨9, by change 9 < 11; decide⟩
  have winner : segments[8].find? (fun entry => entry.route.see == 1002) = some arm := rfl
  have certificate : certifiedSegment catalog 8 0xFF20FC00#32 0x78208000#32 none 1002 = true := by
      decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 8 segmentIndex none 1002 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true (ready_see form s
        ready)) certificate winner
  rw [exactCall]
  simp only [bumpsState, List.foldl]
  have h_size : (encode x).extractLsb' 30 2 = 1#2 := sliceOfMask (lo := 30) (len := 2) pinned (by
      decide)
  change decode_swph_aarch64_instrs_memory_atomicops_swp (Sail.BitVec.slice (encode x) 0 5)
      (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice
      (encode x) 22 1) (Sail.BitVec.slice (encode x) 23 1) (Sail.BitVec.slice (encode x) 30 2) _ = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_Rs, field_R, field_A, h_size]
  let st := { s with regs := Register.SEE.set form.seeIndex s.regs }
  change decode_swph_aarch64_instrs_memory_atomicops_swp _ _ _ _ _ _ st = EStateM.bind
      (__ArmCertEndOfDecode ()) (fun _ => body x) st
  unfold body
  rw [← move_after_end .FEAT_LSE st _ _ ready.aarch64 ready.aa64el0]
  cases hf : featureAt st.regs .FEAT_LSE
  · simp only [decode_swph_aarch64_instrs_memory_atomicops_swp, HaveAtomicExt, feature_run, bind,
      EStateM.bind, hf, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  · have h31 := int_bne31 x.Rn.toNat
    simp only [decode_swph_aarch64_instrs_memory_atomicops_swp, HaveAtomicExt, feature_run, bind,
        EStateM.bind, hf, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, rawBody, h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast]; rfl

private theorem exec_eq : ExecEqM body prog := by
  intro x s hm
  refine featGuard_run .FEAT_LSE (rawBody x) _ s ?_
  exact swpSingle_run _ _ 16 32 (by decide) (by decide) (by decide) x.Rn x.Rs x.Rt s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (prog x)) [] :=
  ranged_bti_eod_run decode_eq exec_eq
end SWPH

end IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic1
