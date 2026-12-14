/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLS64KitB

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep
open IsaWitness.Std.MemStep IsaWitness.Std.LdstKit IsaWitness.Std.EodCases
open IsaWitness.Std.SimdAccess (el2At el2Sites hostAt hostSites hcrTge el3TrapUndefined)
open IsaWitness.Std.Forms.AddSubShift (rd64 writeX64)
open IsaWitness.Std.Forms.Branch (hcrxAvailable)
open IsaWitness.Std.LdstKit.BigEnd (bigEndProg bigEndState bigEnd0)
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedKit
open IsaWitness.ModelIface.ModelFacts.Add.LS64Frame.Facts
open IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts
open IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Branch.GcsPlan.Hcrx.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Ordered.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.RangeTransfer.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Single.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Writeback.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescEL0.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MpamEL0.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part0
open IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part1
open IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts
open IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts
open IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts
open IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts
open IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1
open IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.LdstSegments IsaWitness.ModelIface.Decode.LdstRouting
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLS64KitA
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLS64KitB
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLS64

variable
  [IsaWitness.ModelIface.ModelFacts.Add.LS64Frame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Branch.GcsPlan.Hcrx.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Ordered.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.RangeTransfer.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Single.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Writeback.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescEL0.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MpamEL0.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part0]
  [IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part1]
  [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]
  [IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]

namespace Ld64b

abbrev form : Form := .«ld64b_aarch64_instrs_memory_atomicops_ld_acc»

structure Fields where
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 0x3E0FF4#22 +++ x.Rn +++ x.Rt

/-- The encodings LD64B accepts: `Rt` even and `Rt<4:3> ≠ 11`. -/
def valid (x : Fields) : Bool := x.Rt.toNat % 2 == 0 && x.Rt.toNat < 24

def tc (x : Fields) : Bool := ((x.Rn.toNat : Int) != 31)

noncomputable def execBody (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_atomicops_ld_acc lst_64b .MemOp_LOAD x.Rn.toNat x.Rt.toNat (tc x)

def undef : Prog := .raise (fun _ => .Error_Undefined ())

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog :=
  .test (fun s => featureAt s.regs .FEAT_LS64 && valid x)
    (EodCases.eodW b (ld64Prog x.Rn x.Rt (tc x))) (EodCases.eodW b undef)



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
  show encode x &&& 0xFFFFFC00#32 = 0xF83FD000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 524
    (decode_ld64b_aarch64_instrs_memory_atomicops_ld_acc x.Rt x.Rn) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFFFFC00#32 = 0xF83FD000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 2 < segments.length := by
    change 2 < 9
    decide
  let arm := List.get segments[2] ⟨10, by change 10 < 34; decide⟩
  have winner : segments[2].find? (fun entry => entry.route.see == 524) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 2 0xFFFFFC00#32 0xF83FD000#32 none 524 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 2 segmentIndex none 524 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ld64b_aarch64_instrs_memory_atomicops_ld_acc
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5)
    { s with regs := Register.SEE.set 524 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn]

private theorem reject_eq : ∀ Rt : BitVec 5,
    ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb Rt 4 3) == 0b11#2) ||
      (BitVec.setWidth 1 (BitVec.join1 [BitVec.access Rt 0]) == 1#1)) = !(Rt.toNat % 2 == 0 &&
          Rt.toNat < 24) := by
  decide

theorem valid_bound (x : Fields) (h : valid x = true) : x.Rt.toNat + 7 < 31 := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  omega

private theorem decodeBody (x : Fields) (t : State) :
    decode_ld64b_aarch64_instrs_memory_atomicops_ld_acc x.Rt x.Rn t =
      if (featureAt t.regs .FEAT_LS64 && valid x) = true then
        EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execBody x) t
      else EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => (sailThrow (.Error_Undefined ()) : SailM
          Unit)) t := by
  have hr := reject_eq x.Rt
  unfold decode_ld64b_aarch64_instrs_memory_atomicops_ld_acc
  cases hf : featureAt t.regs .FEAT_LS64 <;> cases hv : valid x <;>
    simp only [valid] at hv <;>
    simp only [HaveFeatLS64, feature_run, hf, hv, hr, bind, EStateM.bind, pure, EStateM.pure,
        execBody, tc,
      Sail.Int.toNatChecked, Int.toNatChecked, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_and, Bool.false_and,
          Bool.and_true,
      Bool.and_false] <;> rfl

theorem decode_eq : EodDecodeEq form encode D [] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (ready_see form s ready)]
  have hm0 := memReady_decode form.seeIndex [] (memReady_of ready)
  let t : State := { s with regs := Register.SEE.set 524 s.regs }
  have hm : MemReady t := hm0
  simp only [decodePrefix, run_setRegs, run_bumps, D, run_test]
  change _ = if (featureAt t.regs .FEAT_LS64 && valid x) = true then
    (EodCases.eodW b (ld64Prog x.Rn x.Rt (tc x))).run t else (EodCases.eodW b undef).run t
  change decode_ld64b_aarch64_instrs_memory_atomicops_ld_acc x.Rt x.Rn t = _
  rw [decodeBody]
  cases hc : (featureAt t.regs .FEAT_LS64 && valid x)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact eod_bind b _ undef _ hb hm.nRW hm.aa64el0 rfl
  · simp only [↓reduceIte]
    simp only [Bool.and_eq_true] at hc
    exact eod_bind b _ _ _ hb hm.nRW hm.aa64el0
      (ld64_run lst_64b x.Rn x.Rt (valid_bound x hc.2) (tc x) _ hm)
end Ld64b

namespace St64b

abbrev form : Form := .«st64b_aarch64_instrs_memory_atomicops_st_acc_st64b»

structure Fields where
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 0x3E0FE4#22 +++ x.Rn +++ x.Rt

/-- The encodings ST64B accepts: `Rt` even and `Rt<4:3> ≠ 11`. -/
def valid (x : Fields) : Bool := x.Rt.toNat % 2 == 0 && x.Rt.toNat < 24

def tc (x : Fields) : Bool := ((x.Rn.toNat : Int) != 31)

noncomputable def execBody (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_atomicops_st_acc_st64b lst_64b .MemOp_STORE x.Rn.toNat x.Rt.toNat
      (tc x)

def undef : Prog := .raise (fun _ => .Error_Undefined ())

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog :=
  .test (fun s => featureAt s.regs .FEAT_LS64 && valid x)
    (EodCases.eodW b (st64bProg x.Rn x.Rt (tc x))) (EodCases.eodW b undef)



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
  show encode x &&& 0xFFFFFC00#32 = 0xF83F9000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 972
    (decode_st64b_aarch64_instrs_memory_atomicops_st_acc_st64b x.Rt x.Rn) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFFFFC00#32 = 0xF83F9000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 7 < segments.length := by
    change 7 < 9
    decide
  let arm := List.get segments[7] ⟨31, by change 31 < 42; decide⟩
  have winner : segments[7].find? (fun entry => entry.route.see == 972) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 7 0xFFFFFC00#32 0xF83F9000#32 none 972 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 7 segmentIndex none 972 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_st64b_aarch64_instrs_memory_atomicops_st_acc_st64b
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5)
    { s with regs := Register.SEE.set 972 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn]

private theorem reject_eq : ∀ Rt : BitVec 5,
    ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb Rt 4 3) == 0b11#2) ||
      (BitVec.setWidth 1 (BitVec.join1 [BitVec.access Rt 0]) == 1#1)) = !(Rt.toNat % 2 == 0 &&
          Rt.toNat < 24) := by
  decide

theorem valid_bound (x : Fields) (h : valid x = true) : x.Rt.toNat + 7 < 31 := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  omega

private theorem decodeBody (x : Fields) (t : State) :
    decode_st64b_aarch64_instrs_memory_atomicops_st_acc_st64b x.Rt x.Rn t =
      if (featureAt t.regs .FEAT_LS64 && valid x) = true then
        EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execBody x) t
      else EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => (sailThrow (.Error_Undefined ()) : SailM
          Unit)) t := by
  have hr := reject_eq x.Rt
  unfold decode_st64b_aarch64_instrs_memory_atomicops_st_acc_st64b
  cases hf : featureAt t.regs .FEAT_LS64 <;> cases hv : valid x <;>
    simp only [valid] at hv <;>
    simp only [HaveFeatLS64, feature_run, hf, hv, hr, bind, EStateM.bind, pure, EStateM.pure,
        execBody, tc,
      Sail.Int.toNatChecked, Int.toNatChecked, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_and, Bool.false_and,
          Bool.and_true,
      Bool.and_false] <;> rfl

theorem decode_eq : EodDecodeEq form encode D [] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (ready_see form s ready)]
  have hm0 := memReady_decode form.seeIndex [] (memReady_of ready)
  let t : State := { s with regs := Register.SEE.set 972 s.regs }
  have hm : MemReady t := hm0
  simp only [decodePrefix, run_setRegs, run_bumps, D, run_test]
  change _ = if (featureAt t.regs .FEAT_LS64 && valid x) = true then
    (EodCases.eodW b (st64bProg x.Rn x.Rt (tc x))).run t else (EodCases.eodW b undef).run t
  change decode_st64b_aarch64_instrs_memory_atomicops_st_acc_st64b x.Rt x.Rn t = _
  rw [decodeBody]
  cases hc : (featureAt t.regs .FEAT_LS64 && valid x)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact eod_bind b _ undef _ hb hm.nRW hm.aa64el0 rfl
  · simp only [↓reduceIte]
    simp only [Bool.and_eq_true] at hc
    exact eod_bind b _ _ _ hb hm.nRW hm.aa64el0
      (st64b_run lst_64b x.Rn x.Rt (valid_bound x hc.2) (tc x) _ hm)
end St64b

namespace St64bv

abbrev form : Form := .«st64bv_aarch64_instrs_memory_atomicops_st_acc_st64bv»

structure Fields where
  Rs : BitVec 5
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 0x7C1#11 +++ x.Rs +++ 0x2C#6 +++ x.Rn +++ x.Rt

/-- The encodings ST64BV accepts: `Rt` even and `Rt<4:3> ≠ 11`. -/
def valid (x : Fields) : Bool := x.Rt.toNat % 2 == 0 && x.Rt.toNat < 24

def tc (x : Fields) : Bool := ((x.Rn.toNat : Int) != 31)

noncomputable def execBody (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_atomicops_st_acc_st64bv x.Rs lst_64bv .MemOp_STORE x.Rn.toNat
      x.Rs.toNat x.Rt.toNat (tc x)

def undef : Prog := .raise (fun _ => .Error_Undefined ())

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog :=
  .test (fun s => featureAt s.regs .FEAT_LS64_V && valid x)
    (EodCases.eodW b (stvProg x.Rn x.Rt x.Rs (tc x))) (EodCases.eodW b undef)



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
  show encode x &&& 0xFFE0FC00#32 = 0xF820B000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 973
    (decode_st64bv_aarch64_instrs_memory_atomicops_st_acc_st64bv x.Rt x.Rn x.Rs) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFE0FC00#32 = 0xF820B000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 7 < segments.length := by
    change 7 < 9
    decide
  let arm := List.get segments[7] ⟨32, by change 32 < 42; decide⟩
  have winner : segments[7].find? (fun entry => entry.route.see == 973) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 7 0xFFE0FC00#32 0xF820B000#32 none 973 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 7 segmentIndex none 973 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_st64bv_aarch64_instrs_memory_atomicops_st_acc_st64bv
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 16 5)
    { s with regs := Register.SEE.set 973 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_Rs]

private theorem reject_eq : ∀ Rt : BitVec 5,
    ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb Rt 4 3) == 0b11#2) ||
      (BitVec.setWidth 1 (BitVec.join1 [BitVec.access Rt 0]) == 1#1)) = !(Rt.toNat % 2 == 0 &&
          Rt.toNat < 24) := by
  decide

theorem valid_bound (x : Fields) (h : valid x = true) : x.Rt.toNat + 7 < 31 := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  omega

private theorem decodeBody (x : Fields) (t : State) :
    decode_st64bv_aarch64_instrs_memory_atomicops_st_acc_st64bv x.Rt x.Rn x.Rs t =
      if (featureAt t.regs .FEAT_LS64_V && valid x) = true then
        EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execBody x) t
      else EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => (sailThrow (.Error_Undefined ()) : SailM
          Unit)) t := by
  have hr := reject_eq x.Rt
  unfold decode_st64bv_aarch64_instrs_memory_atomicops_st_acc_st64bv
  cases hf : featureAt t.regs .FEAT_LS64_V <;> cases hv : valid x <;>
    simp only [valid] at hv <;>
    simp only [HaveFeatLS64_V, feature_run, hf, hv, hr, bind, EStateM.bind, pure, EStateM.pure,
        execBody, tc,
      Sail.Int.toNatChecked, Int.toNatChecked, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_and, Bool.false_and,
          Bool.and_true,
      Bool.and_false] <;> rfl

theorem decode_eq : EodDecodeEq form encode D [] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (ready_see form s ready)]
  have hm0 := memReady_decode form.seeIndex [] (memReady_of ready)
  let t : State := { s with regs := Register.SEE.set 973 s.regs }
  have hm : MemReady t := hm0
  simp only [decodePrefix, run_setRegs, run_bumps, D, run_test]
  change _ = if (featureAt t.regs .FEAT_LS64_V && valid x) = true then
    (EodCases.eodW b (stvProg x.Rn x.Rt x.Rs (tc x))).run t else (EodCases.eodW b undef).run t
  change decode_st64bv_aarch64_instrs_memory_atomicops_st_acc_st64bv x.Rt x.Rn x.Rs t = _
  rw [decodeBody]
  cases hc : (featureAt t.regs .FEAT_LS64_V && valid x)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact eod_bind b _ undef _ hb hm.nRW hm.aa64el0 rfl
  · simp only [↓reduceIte]
    simp only [Bool.and_eq_true] at hc
    exact eod_bind b _ _ _ hb hm.nRW hm.aa64el0
      (stv_run lst_64bv x.Rn x.Rt x.Rs (valid_bound x hc.2) (tc x) _ hm)
end St64bv

namespace St64bv0

abbrev form : Form := .«st64bv0_aarch64_instrs_memory_atomicops_st_acc_st64bv0»

structure Fields where
  Rs : BitVec 5
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 0x7C1#11 +++ x.Rs +++ 0x28#6 +++ x.Rn +++ x.Rt

/-- The encodings ST64BV0 accepts: `Rt` even and `Rt<4:3> ≠ 11`. -/
def valid (x : Fields) : Bool := x.Rt.toNat % 2 == 0 && x.Rt.toNat < 24

def tc (x : Fields) : Bool := ((x.Rn.toNat : Int) != 31)

noncomputable def execBody (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_atomicops_st_acc_st64bv0 x.Rs lst_64bv0 .MemOp_STORE x.Rn.toNat
      x.Rs.toNat x.Rt.toNat (tc x)

def undef : Prog := .raise (fun _ => .Error_Undefined ())

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog :=
  .test (fun s => featureAt s.regs .FEAT_LS64_ACCDATA && valid x)
    (EodCases.eodW b (stvoProg x.Rn x.Rt x.Rs (tc x))) (EodCases.eodW b undef)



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
  show encode x &&& 0xFFE0FC00#32 = 0xF820A000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 974
    (decode_st64bv0_aarch64_instrs_memory_atomicops_st_acc_st64bv0 x.Rt x.Rn x.Rs) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFE0FC00#32 = 0xF820A000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 7 < segments.length := by
    change 7 < 9
    decide
  let arm := List.get segments[7] ⟨33, by change 33 < 42; decide⟩
  have winner : segments[7].find? (fun entry => entry.route.see == 974) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 7 0xFFE0FC00#32 0xF820A000#32 none 974 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 7 segmentIndex none 974 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_st64bv0_aarch64_instrs_memory_atomicops_st_acc_st64bv0
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 16 5)
    { s with regs := Register.SEE.set 974 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_Rs]

private theorem reject_eq : ∀ Rt : BitVec 5,
    ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb Rt 4 3) == 0b11#2) ||
      (BitVec.setWidth 1 (BitVec.join1 [BitVec.access Rt 0]) == 1#1)) = !(Rt.toNat % 2 == 0 &&
          Rt.toNat < 24) := by
  decide

theorem valid_bound (x : Fields) (h : valid x = true) : x.Rt.toNat + 7 < 31 := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  omega

private theorem decodeBody (x : Fields) (t : State) :
    decode_st64bv0_aarch64_instrs_memory_atomicops_st_acc_st64bv0 x.Rt x.Rn x.Rs t =
      if (featureAt t.regs .FEAT_LS64_ACCDATA && valid x) = true then
        EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execBody x) t
      else EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => (sailThrow (.Error_Undefined ()) : SailM
          Unit)) t := by
  have hr := reject_eq x.Rt
  unfold decode_st64bv0_aarch64_instrs_memory_atomicops_st_acc_st64bv0
  cases hf : featureAt t.regs .FEAT_LS64_ACCDATA <;> cases hv : valid x <;>
    simp only [valid] at hv <;>
    simp only [HaveFeatLS64_ACCDATA, feature_run, hf, hv, hr, bind, EStateM.bind, pure,
        EStateM.pure, execBody, tc,
      Sail.Int.toNatChecked, Int.toNatChecked, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_and, Bool.false_and,
          Bool.and_true,
      Bool.and_false] <;> rfl

theorem decode_eq : EodDecodeEq form encode D [] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (ready_see form s ready)]
  have hm0 := memReady_decode form.seeIndex [] (memReady_of ready)
  let t : State := { s with regs := Register.SEE.set 974 s.regs }
  have hm : MemReady t := hm0
  simp only [decodePrefix, run_setRegs, run_bumps, D, run_test]
  change _ = if (featureAt t.regs .FEAT_LS64_ACCDATA && valid x) = true then
    (EodCases.eodW b (stvoProg x.Rn x.Rt x.Rs (tc x))).run t else (EodCases.eodW b undef).run t
  change decode_st64bv0_aarch64_instrs_memory_atomicops_st_acc_st64bv0 x.Rt x.Rn x.Rs t = _
  rw [decodeBody]
  cases hc : (featureAt t.regs .FEAT_LS64_ACCDATA && valid x)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact eod_bind b _ undef _ hb hm.nRW hm.aa64el0 rfl
  · simp only [↓reduceIte]
    simp only [Bool.and_eq_true] at hc
    exact eod_bind b _ _ _ hb hm.nRW hm.aa64el0
      (stvo_run lst_64bv0 x.Rn x.Rt x.Rs (valid_bound x hc.2) (tc x) _ hm)
end St64bv0

end IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLS64
