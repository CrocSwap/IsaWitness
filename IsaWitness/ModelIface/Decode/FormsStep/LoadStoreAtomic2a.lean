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

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2a

namespace LDADD

abbrev form : Form := .«ldadd_aarch64_instrs_memory_atomicops_ld»

structure Fields where
  sf : BitVec 1
  A : BitVec 1
  R : BitVec 1
  Rs : BitVec 5
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 1#1 +++ x.sf +++ 56#6 +++ x.A +++ x.R +++ 1#1 +++ x.Rs +++
    0#6 +++ x.Rn +++ x.Rt

def dsz (x : Fields) : Nat := if x.sf = 1#1 then 64 else 32

def prog (bti : Bool) (x : Fields) : Prog :=
  lseBumpEodProg bti 4368 (atomicLdProg ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1) (x.Rt != 31#5)
      MemAtomicOp.MemAtomicOp_ADD (dsz x) (dsz x) x.Rn x.Rs x.Rt)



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
  show encode x &&& 0xBF20FC00#32 = 0xB8200000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem decode_eq : EodDecodeEq form encode prog [] := by
  intro b real _ x pc s ready hb
  have pinned : encode x &&& 0xBF20FC00#32 = 0xB8200000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 2 < segments.length := by change 2 < 9; decide
  let arm := List.get segments[2] ⟨11, by change 11 < 34; decide⟩
  have winner : segments[2].find? (fun entry => entry.route.see == 525) = some arm := rfl
  have certificate : certifiedSegment catalog 2 0xBF20FC00#32 0xB8200000#32 none 525 = true := by
      decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 2 segmentIndex none 525 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true (ready_see form s
        ready)) certificate winner
  rw [exactCall]
  have h_size : (encode x).extractLsb' 30 2 = 1#1 +++ x.sf := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have h_opc : (encode x).extractLsb' 12 3 = 0#3 := sliceOfMask (lo := 12) (len := 3) pinned (by
      decide)
  change decode_ldadd_aarch64_instrs_memory_atomicops_ld (Sail.BitVec.slice (encode x) 0 5)
      (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 12 3) (Sail.BitVec.slice
      (encode x) 16 5) (Sail.BitVec.slice (encode x) 22 1) (Sail.BitVec.slice (encode x) 23 1)
      (Sail.BitVec.slice (encode x) 30 2) _ = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, h_opc, field_Rs, field_R, field_A, h_size]
  let st := { s with regs := Register.SEE.set form.seeIndex s.regs }
  change decode_ldadd_aarch64_instrs_memory_atomicops_ld _ _ _ _ _ _ _ st = (prog b x).run st
  have h31 := int_bne31 x.Rn.toNat
  have hmr : MemReady (bumpState 4368 st) := memReady_decode form.seeIndex [4368] (memReady_of
      ready)
  rcases hsf : x.sf.toNat with _ | _
  · have h0 : x.sf = 0#1 := by bv_omega
    have hbody := atomicLd_run ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1) (x.Rt != 31#5)
        MemAtomicOp.MemAtomicOp_ADD 32 32
      (by decide) (by decide) (by decide) x.Rn x.Rs x.Rt (bumpState 4368 st) hmr
    have hlse := lseBumpEod_run b 4368 (do undefined_MemAtomicOp (← occLabel 4368) ()) _ _ st hb
        ready.aarch64 ready.aa64el0 ⟨_, rfl⟩ hbody
    simp only [decode_ldadd_aarch64_instrs_memory_atomicops_ld, prog, dsz, h0, h31,
        Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte]
    exact hlse
  · have h1 : x.sf = 1#1 := by bv_omega
    have hbody := atomicLd_run ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1) (x.Rt != 31#5)
        MemAtomicOp.MemAtomicOp_ADD 64 64
      (by decide) (by decide) (by decide) x.Rn x.Rs x.Rt (bumpState 4368 st) hmr
    have hlse := lseBumpEod_run b 4368 (do undefined_MemAtomicOp (← occLabel 4368) ()) _ _ st hb
        ready.aarch64 ready.aa64el0 ⟨_, rfl⟩ hbody
    simp only [decode_ldadd_aarch64_instrs_memory_atomicops_ld, prog, dsz, h1, h31,
        Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte]
    exact hlse
end LDADD

namespace LDADDB


abbrev form : Form := .«ldaddb_aarch64_instrs_memory_atomicops_ld»

structure Fields where
  A : BitVec 1
  R : BitVec 1
  Rs : BitVec 5
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 56#8 +++ x.A +++ x.R +++ 1#1 +++ x.Rs +++ 0#6 +++ x.Rn +++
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
  show encode x &&& 0xFF20FC00#32 = 0x38200000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

def prog (bti : Bool) (x : Fields) : Prog :=
  lseBumpEodProg bti 4369 (atomicLdProg ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1) (x.Rt != 31#5)
      MemAtomicOp.MemAtomicOp_ADD 8 32 x.Rn x.Rs x.Rt)

theorem decode_eq : EodDecodeEq form encode prog [] := by
  intro b real _ x pc s ready hb
  have pinned : encode x &&& 0xFF20FC00#32 = 0x38200000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 2 < segments.length := by change 2 < 9; decide
  let arm := List.get segments[2] ⟨12, by change 12 < 34; decide⟩
  have winner : segments[2].find? (fun entry => entry.route.see == 526) = some arm := rfl
  have certificate : certifiedSegment catalog 2 0xFF20FC00#32 0x38200000#32 none 526 = true := by
      decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 2 segmentIndex none 526 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true (ready_see form s
        ready)) certificate winner
  rw [exactCall]
  have h_size : (encode x).extractLsb' 30 2 = 0#2 := sliceOfMask (lo := 30) (len := 2) pinned (by
      decide)
  have h_opc : (encode x).extractLsb' 12 3 = 0#3 := sliceOfMask (lo := 12) (len := 3) pinned (by
      decide)
  change decode_ldaddb_aarch64_instrs_memory_atomicops_ld (Sail.BitVec.slice (encode x) 0 5)
      (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 12 3) (Sail.BitVec.slice
      (encode x) 16 5) (Sail.BitVec.slice (encode x) 22 1) (Sail.BitVec.slice (encode x) 23 1)
      (Sail.BitVec.slice (encode x) 30 2) _ = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, h_opc, field_Rs, field_R, field_A, h_size]
  let st := { s with regs := Register.SEE.set form.seeIndex s.regs }
  change decode_ldaddb_aarch64_instrs_memory_atomicops_ld _ _ _ _ _ _ _ st = (prog b x).run st
  have h31 := int_bne31 x.Rn.toNat
  have hmr : MemReady (bumpState 4369 st) := memReady_decode form.seeIndex [4369] (memReady_of
      ready)
  have hbody := atomicLd_run ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1) (x.Rt != 31#5)
      MemAtomicOp.MemAtomicOp_ADD 8 32
    (by decide) (by decide) (by decide) x.Rn x.Rs x.Rt (bumpState 4369 st) hmr
  have hlse := lseBumpEod_run b 4369 (do undefined_MemAtomicOp (← occLabel 4369) ()) _ _ st hb
      ready.aarch64 ready.aa64el0 ⟨_, rfl⟩ hbody
  simp only [decode_ldaddb_aarch64_instrs_memory_atomicops_ld, prog, h31, Sail.Int.toNatChecked,
      Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte]
  exact hlse
end LDADDB

namespace LDADDH


abbrev form : Form := .«ldaddh_aarch64_instrs_memory_atomicops_ld»

structure Fields where
  A : BitVec 1
  R : BitVec 1
  Rs : BitVec 5
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 120#8 +++ x.A +++ x.R +++ 1#1 +++ x.Rs +++ 0#6 +++ x.Rn +++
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
  show encode x &&& 0xFF20FC00#32 = 0x78200000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

def prog (bti : Bool) (x : Fields) : Prog :=
  lseBumpEodProg bti 4370 (atomicLdProg ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1) (x.Rt != 31#5)
      MemAtomicOp.MemAtomicOp_ADD 16 32 x.Rn x.Rs x.Rt)

theorem decode_eq : EodDecodeEq form encode prog [] := by
  intro b real _ x pc s ready hb
  have pinned : encode x &&& 0xFF20FC00#32 = 0x78200000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 2 < segments.length := by change 2 < 9; decide
  let arm := List.get segments[2] ⟨13, by change 13 < 34; decide⟩
  have winner : segments[2].find? (fun entry => entry.route.see == 527) = some arm := rfl
  have certificate : certifiedSegment catalog 2 0xFF20FC00#32 0x78200000#32 none 527 = true := by
      decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 2 segmentIndex none 527 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true (ready_see form s
        ready)) certificate winner
  rw [exactCall]
  have h_size : (encode x).extractLsb' 30 2 = 1#2 := sliceOfMask (lo := 30) (len := 2) pinned (by
      decide)
  have h_opc : (encode x).extractLsb' 12 3 = 0#3 := sliceOfMask (lo := 12) (len := 3) pinned (by
      decide)
  change decode_ldaddh_aarch64_instrs_memory_atomicops_ld (Sail.BitVec.slice (encode x) 0 5)
      (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 12 3) (Sail.BitVec.slice
      (encode x) 16 5) (Sail.BitVec.slice (encode x) 22 1) (Sail.BitVec.slice (encode x) 23 1)
      (Sail.BitVec.slice (encode x) 30 2) _ = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, h_opc, field_Rs, field_R, field_A, h_size]
  let st := { s with regs := Register.SEE.set form.seeIndex s.regs }
  change decode_ldaddh_aarch64_instrs_memory_atomicops_ld _ _ _ _ _ _ _ st = (prog b x).run st
  have h31 := int_bne31 x.Rn.toNat
  have hmr : MemReady (bumpState 4370 st) := memReady_decode form.seeIndex [4370] (memReady_of
      ready)
  have hbody := atomicLd_run ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1) (x.Rt != 31#5)
      MemAtomicOp.MemAtomicOp_ADD 16 32
    (by decide) (by decide) (by decide) x.Rn x.Rs x.Rt (bumpState 4370 st) hmr
  have hlse := lseBumpEod_run b 4370 (do undefined_MemAtomicOp (← occLabel 4370) ()) _ _ st hb
      ready.aarch64 ready.aa64el0 ⟨_, rfl⟩ hbody
  simp only [decode_ldaddh_aarch64_instrs_memory_atomicops_ld, prog, h31, Sail.Int.toNatChecked,
      Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte]
  exact hlse
end LDADDH

namespace LDCLR

abbrev form : Form := .«ldclr_aarch64_instrs_memory_atomicops_ld»

structure Fields where
  sf : BitVec 1
  A : BitVec 1
  R : BitVec 1
  Rs : BitVec 5
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 1#1 +++ x.sf +++ 56#6 +++ x.A +++ x.R +++ 1#1 +++ x.Rs +++
    4#6 +++ x.Rn +++ x.Rt

def dsz (x : Fields) : Nat := if x.sf = 1#1 then 64 else 32

def prog (bti : Bool) (x : Fields) : Prog :=
  lseBumpEodProg bti 4371 (atomicLdProg ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1) (x.Rt != 31#5)
      MemAtomicOp.MemAtomicOp_BIC (dsz x) (dsz x) x.Rn x.Rs x.Rt)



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
  show encode x &&& 0xBF20FC00#32 = 0xB8201000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem decode_eq : EodDecodeEq form encode prog [] := by
  intro b real _ x pc s ready hb
  have pinned : encode x &&& 0xBF20FC00#32 = 0xB8201000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 2 < segments.length := by change 2 < 9; decide
  let arm := List.get segments[2] ⟨14, by change 14 < 34; decide⟩
  have winner : segments[2].find? (fun entry => entry.route.see == 528) = some arm := rfl
  have certificate : certifiedSegment catalog 2 0xBF20FC00#32 0xB8201000#32 none 528 = true := by
      decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 2 segmentIndex none 528 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true (ready_see form s
        ready)) certificate winner
  rw [exactCall]
  have h_size : (encode x).extractLsb' 30 2 = 1#1 +++ x.sf := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have h_opc : (encode x).extractLsb' 12 3 = 1#3 := sliceOfMask (lo := 12) (len := 3) pinned (by
      decide)
  change decode_ldclr_aarch64_instrs_memory_atomicops_ld (Sail.BitVec.slice (encode x) 0 5)
      (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 12 3) (Sail.BitVec.slice
      (encode x) 16 5) (Sail.BitVec.slice (encode x) 22 1) (Sail.BitVec.slice (encode x) 23 1)
      (Sail.BitVec.slice (encode x) 30 2) _ = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, h_opc, field_Rs, field_R, field_A, h_size]
  let st := { s with regs := Register.SEE.set form.seeIndex s.regs }
  change decode_ldclr_aarch64_instrs_memory_atomicops_ld _ _ _ _ _ _ _ st = (prog b x).run st
  have h31 := int_bne31 x.Rn.toNat
  have hmr : MemReady (bumpState 4371 st) := memReady_decode form.seeIndex [4371] (memReady_of
      ready)
  rcases hsf : x.sf.toNat with _ | _
  · have h0 : x.sf = 0#1 := by bv_omega
    have hbody := atomicLd_run ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1) (x.Rt != 31#5)
        MemAtomicOp.MemAtomicOp_BIC 32 32
      (by decide) (by decide) (by decide) x.Rn x.Rs x.Rt (bumpState 4371 st) hmr
    have hlse := lseBumpEod_run b 4371 (do undefined_MemAtomicOp (← occLabel 4371) ()) _ _ st hb
        ready.aarch64 ready.aa64el0 ⟨_, rfl⟩ hbody
    simp only [decode_ldclr_aarch64_instrs_memory_atomicops_ld, prog, dsz, h0, h31,
        Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte]
    exact hlse
  · have h1 : x.sf = 1#1 := by bv_omega
    have hbody := atomicLd_run ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1) (x.Rt != 31#5)
        MemAtomicOp.MemAtomicOp_BIC 64 64
      (by decide) (by decide) (by decide) x.Rn x.Rs x.Rt (bumpState 4371 st) hmr
    have hlse := lseBumpEod_run b 4371 (do undefined_MemAtomicOp (← occLabel 4371) ()) _ _ st hb
        ready.aarch64 ready.aa64el0 ⟨_, rfl⟩ hbody
    simp only [decode_ldclr_aarch64_instrs_memory_atomicops_ld, prog, dsz, h1, h31,
        Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte]
    exact hlse
end LDCLR

end IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2a
