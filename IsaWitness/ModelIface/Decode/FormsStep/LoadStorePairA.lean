/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairKit

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep
open IsaWitness.Std.MemStep IsaWitness.Std.LdstKit IsaWitness.Std.Forms.AddSubShift
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.LdstSegments IsaWitness.ModelIface.Decode.LdstRouting
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedKit
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedWBKit
open IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairKit
open IsaWitness.ModelIface.ModelFacts.Add.LoadStoreKits.Facts
open IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts
open IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts
open IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts
open IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Add1.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.PairFrames.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Single.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Writeback.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescEL0.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part0
open IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part1
open IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts
open IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairA

variable
  [IsaWitness.ModelIface.ModelFacts.Add.LoadStoreKits.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Add1.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.PairFrames.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Single.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Writeback.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescEL0.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part0]
  [IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part1]
  [IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]

namespace Ldnp

abbrev form : Form := .«ldnp_gen_aarch64_instrs_memory_pair_general_no_alloc»

structure Fields where
  sf : BitVec 1
  imm7 : BitVec 7
  Rt2 : BitVec 5
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  x.sf +++ 0b010100001#9 +++ x.imm7 +++ x.Rt2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := if x.sf = 1#1 then 64 else 32

/-- The scaled immediate offset. -/
def offset (x : Fields) : BitVec 64 := if x.sf = 1#1 then sign_extend x.imm7 64 <<< (3 : Int) else
    sign_extend x.imm7 64 <<< (2 : Int)

/-- The access is tag-checked. -/
def tc (x : Fields) : Bool := (x.Rn.toNat != 31)

/-- The two transfer registers coincide. -/
def ovLDP (x : Fields) : Bool := x.Rt.toNat == x.Rt2.toNat

noncomputable def execBody (x : Fields) (rtU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_pair_general_no_alloc (dsz x) .MemOp_LOAD x.Rn.toNat true (offset x)
      false rtU
    x.Rt.toNat x.Rt2.toNat (tc x) false

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog :=
  ldpOverlap b (ovLDP x) fun rtU => pairLoadNAProg (dsz x) x.Rn x.Rt x.Rt2 (offset x) rtU (tc x)



private theorem field_sf (x : Fields) : (encode x).extractLsb' 31 1 = x.sf := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_imm7 (x : Fields) : (encode x).extractLsb' 15 7 = x.imm7 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 7 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rt2 (x : Fields) : (encode x).extractLsb' 10 5 = x.Rt2 := by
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

private theorem field_opc (x : Fields) : (encode x).extractLsb' 30 2 = x.sf +++ 0b0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_L (x : Fields) : (encode x).extractLsb' 22 1 = 0b1#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0x7FC00000#32 = 0x28400000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 599
    (decode_ldnp_gen_aarch64_instrs_memory_pair_general_no_alloc x.Rt x.Rn x.Rt2 x.imm7 0b1#1 (x.sf
        +++ 0b0#1)) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0x7FC00000#32 = 0x28400000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 4 < segments.length := by
    change 4 < 9
    decide
  let arm := List.get segments[4] ⟨23, by change 23 < 26; decide⟩
  have winner : segments[4].find? (fun entry => entry.route.see == 599) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 4 0x7FC00000#32 0x28400000#32 none 599 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 4 segmentIndex none 599 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldnp_gen_aarch64_instrs_memory_pair_general_no_alloc
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 10 5)
    (Sail.BitVec.slice (encode x) 15 7) (Sail.BitVec.slice (encode x) 22 1) (Sail.BitVec.slice
        (encode x) 30 2)
    { s with regs := Register.SEE.set 599 s.regs } = _
  simp only [Sail.BitVec.slice, field_sf, field_imm7, field_Rt2, field_Rn, field_Rt, field_opc,
      field_L]

private theorem decodeBody (x : Fields) (s : State) :
    decode_ldnp_gen_aarch64_instrs_memory_pair_general_no_alloc x.Rt x.Rn x.Rt2 x.imm7 0b1#1 (x.sf
        +++ 0b0#1) s =
      pairDecodeNA (ovLDP x) "sail-inputs/15-instrs64.sail:30921.84-30921.85"
          "sail-inputs/15-instrs64.sail:30935.44-30935.45" true (execBody x) s := by
  rcases x with ⟨sf, imm7, Rt2, Rn, Rt⟩
  rcases bit1_cases sf with rfl | rfl <;>
    simp (config := {decide := true}) [decode_ldnp_gen_aarch64_instrs_memory_pair_general_no_alloc,
        pairDecodeNA, ldpBlock, execBody, dsz, offset, tc, ovLDP,
      undefined_MemOp, Sail.BitVec.access, Sail.BitVec.join1, Sail.Int.toNatChecked,
          Int.toNatChecked,
      natCast_bne31, natCast_beq, bind, EStateM.bind, pure, EStateM.pure] <;> rfl

private theorem exec (x : Fields) (rtU : Bool) (u : State) (hm : MemReady u) :
    execBody x rtU u = (pairLoadNAProg (dsz x) x.Rn x.Rt x.Rt2 (offset x) rtU (tc x)).run u := by
  unfold execBody
  exact pairLoadNA_run (dsz x) (by unfold dsz; split <;> simp) x.Rn x.Rt x.Rt2 (offset x) rtU (tc x)
      u hm

theorem decode_eq : EodDecodeEq form encode D [] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (ready_see form s ready), decodeBody]
  have hm := memReady_decode form.seeIndex [] (memReady_of ready)
  simp only [decodePrefix, run_setRegs, run_bumps, D]
  exact pairDecodeNA_run b _ _ _ true rfl _ _ _ hb hm.nRW hm.aa64el0 (fun rtU u hu => exec x rtU u
      (memReady_regs hu hm))
end Ldnp

namespace LdpOffset

abbrev form : Form := .«ldp_gen_aarch64_instrs_memory_pair_general_offset»

structure Fields where
  sf : BitVec 1
  imm7 : BitVec 7
  Rt2 : BitVec 5
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  x.sf +++ 0b010100101#9 +++ x.imm7 +++ x.Rt2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := if x.sf = 1#1 then 64 else 32

/-- The scaled immediate offset. -/
def offset (x : Fields) : BitVec 64 := if x.sf = 1#1 then sign_extend x.imm7 64 <<< (3 : Int) else
    sign_extend x.imm7 64 <<< (2 : Int)

/-- The access is tag-checked. -/
def tc (x : Fields) : Bool := (x.Rn.toNat != 31)

/-- The writeback overlaps a transfer register. -/
def ovWB (x : Fields) : Bool := false

/-- The two transfer registers coincide. -/
def ovLDP (x : Fields) : Bool := x.Rt.toNat == x.Rt2.toNat

noncomputable def execBody (x : Fields) (rtU wbU wb : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_pair_general_post_idx (dsz x) .MemOp_LOAD x.Rn.toNat false (offset
      x) false rtU false
    x.Rt.toNat x.Rt2.toNat (tc x) wbU wb

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog :=
  pairOverlapLD b (ovWB x) (ovLDP x) false fun rtU wbU wb =>
    pairLoadProg (dsz x) false x.Rn x.Rt x.Rt2 (offset x) false wb wbU rtU (tc x)



private theorem field_sf (x : Fields) : (encode x).extractLsb' 31 1 = x.sf := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_imm7 (x : Fields) : (encode x).extractLsb' 15 7 = x.imm7 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 7 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rt2 (x : Fields) : (encode x).extractLsb' 10 5 = x.Rt2 := by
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

private theorem field_opc (x : Fields) : (encode x).extractLsb' 30 2 = x.sf +++ 0b0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_L (x : Fields) : (encode x).extractLsb' 22 1 = 0b1#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0x7FC00000#32 = 0x29400000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 611
    (decode_ldp_gen_aarch64_instrs_memory_pair_general_offset x.Rt x.Rn x.Rt2 x.imm7 0b1#1 (x.sf +++
        0b0#1)) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0x7FC00000#32 = 0x29400000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 5 < segments.length := by
    change 5 < 9
    decide
  let arm := List.get segments[5] ⟨9, by change 9 < 46; decide⟩
  have winner : segments[5].find? (fun entry => entry.route.see == 611) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 5 0x7FC00000#32 0x29400000#32 none 611 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 5 segmentIndex none 611 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldp_gen_aarch64_instrs_memory_pair_general_offset
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 10 5)
    (Sail.BitVec.slice (encode x) 15 7) (Sail.BitVec.slice (encode x) 22 1) (Sail.BitVec.slice
        (encode x) 30 2)
    { s with regs := Register.SEE.set 611 s.regs } = _
  simp only [Sail.BitVec.slice, field_sf, field_imm7, field_Rt2, field_Rn, field_Rt, field_opc,
      field_L]

private theorem decodeBody (x : Fields) (s : State) :
    decode_ldp_gen_aarch64_instrs_memory_pair_general_offset x.Rt x.Rn x.Rt2 x.imm7 0b1#1 (x.sf +++
        0b0#1) s =
      pairDecodeLD (ovWB x) (ovLDP x) false "sail-inputs/15-instrs64.sail:31798.113-31798.114"
          "sail-inputs/15-instrs64.sail:31836.84-31836.85"
        "sail-inputs/15-instrs64.sail:31850.44-31850.45" true (execBody x) s := by
  rcases x with ⟨sf, imm7, Rt2, Rn, Rt⟩
  rcases bit1_cases sf with rfl | rfl <;>
    simp (config := {decide := true}) [decode_ldp_gen_aarch64_instrs_memory_pair_general_offset,
        pairDecodeLD, wbldBlock, ldpBlock, execBody, dsz, offset, tc, ovWB,
      ovLDP, undefined_MemOp, Sail.BitVec.access, Sail.BitVec.join1, Sail.Int.toNatChecked,
          Int.toNatChecked,
      natCast_bne31, natCast_beq, bind, EStateM.bind, pure, EStateM.pure] <;> rfl

private theorem exec (x : Fields) (rtU wbU wb : Bool) (u : State) (hm : MemReady u) :
    execBody x rtU wbU wb u = (pairLoadProg (dsz x) false x.Rn x.Rt x.Rt2 (offset x) false wb wbU
        rtU (tc x)).run u := by
  unfold execBody
  exact pairLoad_run (dsz x) false (by unfold dsz; split <;> simp) x.Rn x.Rt x.Rt2 (offset x) false
      wb wbU rtU (tc x) u hm

theorem decode_eq : EodDecodeEq form encode D [] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (ready_see form s ready), decodeBody]
  have hm := memReady_decode form.seeIndex [] (memReady_of ready)
  simp only [decodePrefix, run_setRegs, run_bumps, D]
  exact pairDecodeLD_run b _ _ _ _ _ _ true rfl _ _ _ hb hm.nRW hm.aa64el0
    (fun rtU wbU wb u hu => exec x rtU wbU wb u (memReady_regs hu hm))
end LdpOffset

namespace LdpPost

abbrev form : Form := .«ldp_gen_aarch64_instrs_memory_pair_general_post_idx»

structure Fields where
  sf : BitVec 1
  imm7 : BitVec 7
  Rt2 : BitVec 5
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  x.sf +++ 0b010100011#9 +++ x.imm7 +++ x.Rt2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := if x.sf = 1#1 then 64 else 32

/-- The scaled immediate offset. -/
def offset (x : Fields) : BitVec 64 := if x.sf = 1#1 then sign_extend x.imm7 64 <<< (3 : Int) else
    sign_extend x.imm7 64 <<< (2 : Int)

/-- The access is tag-checked. -/
def tc (x : Fields) : Bool := true

/-- The writeback overlaps a transfer register. -/
def ovWB (x : Fields) : Bool := ((x.Rt.toNat == x.Rn.toNat) || (x.Rt2.toNat == x.Rn.toNat)) &&
    (x.Rn.toNat != 31)

/-- The two transfer registers coincide. -/
def ovLDP (x : Fields) : Bool := x.Rt.toNat == x.Rt2.toNat

noncomputable def execBody (x : Fields) (rtU wbU wb : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_pair_general_post_idx (dsz x) .MemOp_LOAD x.Rn.toNat false (offset
      x) true rtU false
    x.Rt.toNat x.Rt2.toNat (tc x) wbU wb

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog :=
  pairOverlapLD b (ovWB x) (ovLDP x) true fun rtU wbU wb =>
    pairLoadProg (dsz x) false x.Rn x.Rt x.Rt2 (offset x) true wb wbU rtU (tc x)



private theorem field_sf (x : Fields) : (encode x).extractLsb' 31 1 = x.sf := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_imm7 (x : Fields) : (encode x).extractLsb' 15 7 = x.imm7 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 7 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rt2 (x : Fields) : (encode x).extractLsb' 10 5 = x.Rt2 := by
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

private theorem field_opc (x : Fields) : (encode x).extractLsb' 30 2 = x.sf +++ 0b0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_L (x : Fields) : (encode x).extractLsb' 22 1 = 0b1#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0x7FC00000#32 = 0x28C00000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 609
    (decode_ldp_gen_aarch64_instrs_memory_pair_general_post_idx x.Rt x.Rn x.Rt2 x.imm7 0b1#1 (x.sf
        +++ 0b0#1)) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0x7FC00000#32 = 0x28C00000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 5 < segments.length := by
    change 5 < 9
    decide
  let arm := List.get segments[5] ⟨7, by change 7 < 46; decide⟩
  have winner : segments[5].find? (fun entry => entry.route.see == 609) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 5 0x7FC00000#32 0x28C00000#32 none 609 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 5 segmentIndex none 609 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldp_gen_aarch64_instrs_memory_pair_general_post_idx
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 10 5)
    (Sail.BitVec.slice (encode x) 15 7) (Sail.BitVec.slice (encode x) 22 1) (Sail.BitVec.slice
        (encode x) 30 2)
    { s with regs := Register.SEE.set 609 s.regs } = _
  simp only [Sail.BitVec.slice, field_sf, field_imm7, field_Rt2, field_Rn, field_Rt, field_opc,
      field_L]

private theorem decodeBody (x : Fields) (s : State) :
    decode_ldp_gen_aarch64_instrs_memory_pair_general_post_idx x.Rt x.Rn x.Rt2 x.imm7 0b1#1 (x.sf
        +++ 0b0#1) s =
      pairDecodeLD (ovWB x) (ovLDP x) true "sail-inputs/15-instrs64.sail:31620.113-31620.114"
          "sail-inputs/15-instrs64.sail:31658.84-31658.85"
        "sail-inputs/15-instrs64.sail:31672.44-31672.45" true (execBody x) s := by
  rcases x with ⟨sf, imm7, Rt2, Rn, Rt⟩
  rcases bit1_cases sf with rfl | rfl <;>
    simp (config := {decide := true}) [decode_ldp_gen_aarch64_instrs_memory_pair_general_post_idx,
        pairDecodeLD, wbldBlock, ldpBlock, execBody, dsz, offset, tc, ovWB,
      ovLDP, undefined_MemOp, Sail.BitVec.access, Sail.BitVec.join1, Sail.Int.toNatChecked,
          Int.toNatChecked,
      natCast_bne31, natCast_beq, bind, EStateM.bind, pure, EStateM.pure] <;> rfl

private theorem exec (x : Fields) (rtU wbU wb : Bool) (u : State) (hm : MemReady u) :
    execBody x rtU wbU wb u = (pairLoadProg (dsz x) false x.Rn x.Rt x.Rt2 (offset x) true wb wbU rtU
        (tc x)).run u := by
  unfold execBody
  exact pairLoad_run (dsz x) false (by unfold dsz; split <;> simp) x.Rn x.Rt x.Rt2 (offset x) true
      wb wbU rtU (tc x) u hm

theorem decode_eq : EodDecodeEq form encode D [] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (ready_see form s ready), decodeBody]
  have hm := memReady_decode form.seeIndex [] (memReady_of ready)
  simp only [decodePrefix, run_setRegs, run_bumps, D]
  exact pairDecodeLD_run b _ _ _ _ _ _ true rfl _ _ _ hb hm.nRW hm.aa64el0
    (fun rtU wbU wb u hu => exec x rtU wbU wb u (memReady_regs hu hm))
end LdpPost

namespace LdpPre

abbrev form : Form := .«ldp_gen_aarch64_instrs_memory_pair_general_pre_idx»

structure Fields where
  sf : BitVec 1
  imm7 : BitVec 7
  Rt2 : BitVec 5
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  x.sf +++ 0b010100111#9 +++ x.imm7 +++ x.Rt2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := if x.sf = 1#1 then 64 else 32

/-- The scaled immediate offset. -/
def offset (x : Fields) : BitVec 64 := if x.sf = 1#1 then sign_extend x.imm7 64 <<< (3 : Int) else
    sign_extend x.imm7 64 <<< (2 : Int)

/-- The access is tag-checked. -/
def tc (x : Fields) : Bool := true

/-- The writeback overlaps a transfer register. -/
def ovWB (x : Fields) : Bool := ((x.Rt.toNat == x.Rn.toNat) || (x.Rt2.toNat == x.Rn.toNat)) &&
    (x.Rn.toNat != 31)

/-- The two transfer registers coincide. -/
def ovLDP (x : Fields) : Bool := x.Rt.toNat == x.Rt2.toNat

noncomputable def execBody (x : Fields) (rtU wbU wb : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_pair_general_post_idx (dsz x) .MemOp_LOAD x.Rn.toNat false (offset
      x) false rtU false
    x.Rt.toNat x.Rt2.toNat (tc x) wbU wb

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog :=
  pairOverlapLD b (ovWB x) (ovLDP x) true fun rtU wbU wb =>
    pairLoadProg (dsz x) false x.Rn x.Rt x.Rt2 (offset x) false wb wbU rtU (tc x)



private theorem field_sf (x : Fields) : (encode x).extractLsb' 31 1 = x.sf := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_imm7 (x : Fields) : (encode x).extractLsb' 15 7 = x.imm7 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 7 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rt2 (x : Fields) : (encode x).extractLsb' 10 5 = x.Rt2 := by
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

private theorem field_opc (x : Fields) : (encode x).extractLsb' 30 2 = x.sf +++ 0b0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_L (x : Fields) : (encode x).extractLsb' 22 1 = 0b1#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0x7FC00000#32 = 0x29C00000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 610
    (decode_ldp_gen_aarch64_instrs_memory_pair_general_pre_idx x.Rt x.Rn x.Rt2 x.imm7 0b1#1 (x.sf
        +++ 0b0#1)) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0x7FC00000#32 = 0x29C00000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 5 < segments.length := by
    change 5 < 9
    decide
  let arm := List.get segments[5] ⟨8, by change 8 < 46; decide⟩
  have winner : segments[5].find? (fun entry => entry.route.see == 610) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 5 0x7FC00000#32 0x29C00000#32 none 610 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 5 segmentIndex none 610 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldp_gen_aarch64_instrs_memory_pair_general_pre_idx
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 10 5)
    (Sail.BitVec.slice (encode x) 15 7) (Sail.BitVec.slice (encode x) 22 1) (Sail.BitVec.slice
        (encode x) 30 2)
    { s with regs := Register.SEE.set 610 s.regs } = _
  simp only [Sail.BitVec.slice, field_sf, field_imm7, field_Rt2, field_Rn, field_Rt, field_opc,
      field_L]

private theorem decodeBody (x : Fields) (s : State) :
    decode_ldp_gen_aarch64_instrs_memory_pair_general_pre_idx x.Rt x.Rn x.Rt2 x.imm7 0b1#1 (x.sf +++
        0b0#1) s =
      pairDecodeLD (ovWB x) (ovLDP x) true "sail-inputs/15-instrs64.sail:31709.113-31709.114"
          "sail-inputs/15-instrs64.sail:31747.84-31747.85"
        "sail-inputs/15-instrs64.sail:31761.44-31761.45" true (execBody x) s := by
  rcases x with ⟨sf, imm7, Rt2, Rn, Rt⟩
  rcases bit1_cases sf with rfl | rfl <;>
    simp (config := {decide := true}) [decode_ldp_gen_aarch64_instrs_memory_pair_general_pre_idx,
        pairDecodeLD, wbldBlock, ldpBlock, execBody, dsz, offset, tc, ovWB,
      ovLDP, undefined_MemOp, Sail.BitVec.access, Sail.BitVec.join1, Sail.Int.toNatChecked,
          Int.toNatChecked,
      natCast_bne31, natCast_beq, bind, EStateM.bind, pure, EStateM.pure] <;> rfl

private theorem exec (x : Fields) (rtU wbU wb : Bool) (u : State) (hm : MemReady u) :
    execBody x rtU wbU wb u = (pairLoadProg (dsz x) false x.Rn x.Rt x.Rt2 (offset x) false wb wbU
        rtU (tc x)).run u := by
  unfold execBody
  exact pairLoad_run (dsz x) false (by unfold dsz; split <;> simp) x.Rn x.Rt x.Rt2 (offset x) false
      wb wbU rtU (tc x) u hm

theorem decode_eq : EodDecodeEq form encode D [] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (ready_see form s ready), decodeBody]
  have hm := memReady_decode form.seeIndex [] (memReady_of ready)
  simp only [decodePrefix, run_setRegs, run_bumps, D]
  exact pairDecodeLD_run b _ _ _ _ _ _ true rfl _ _ _ hb hm.nRW hm.aa64el0
    (fun rtU wbU wb u hu => exec x rtU wbU wb u (memReady_regs hu hm))
end LdpPre

namespace LdpswOffset

abbrev form : Form := .«ldpsw_aarch64_instrs_memory_pair_general_offset»

structure Fields where
  imm7 : BitVec 7
  Rt2 : BitVec 5
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b0110100101#10 +++ x.imm7 +++ x.Rt2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 32

/-- The scaled immediate offset. -/
def offset (x : Fields) : BitVec 64 := sign_extend x.imm7 64 <<< (2 : Int)

/-- The access is tag-checked. -/
def tc (x : Fields) : Bool := (x.Rn.toNat != 31)

/-- The writeback overlaps a transfer register. -/
def ovWB (x : Fields) : Bool := false

/-- The two transfer registers coincide. -/
def ovLDP (x : Fields) : Bool := x.Rt.toNat == x.Rt2.toNat

noncomputable def execBody (x : Fields) (rtU wbU wb : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_pair_general_post_idx (dsz x) .MemOp_LOAD x.Rn.toNat false (offset
      x) false rtU true
    x.Rt.toNat x.Rt2.toNat (tc x) wbU wb

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog :=
  pairOverlapLD b (ovWB x) (ovLDP x) false fun rtU wbU wb =>
    pairLoadProg (dsz x) true x.Rn x.Rt x.Rt2 (offset x) false wb wbU rtU (tc x)



private theorem field_imm7 (x : Fields) : (encode x).extractLsb' 15 7 = x.imm7 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 7 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rt2 (x : Fields) : (encode x).extractLsb' 10 5 = x.Rt2 := by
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

private theorem field_opc (x : Fields) : (encode x).extractLsb' 30 2 = 0b01#2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_L (x : Fields) : (encode x).extractLsb' 22 1 = 0b1#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xFFC00000#32 = 0x69400000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 614
    (decode_ldpsw_aarch64_instrs_memory_pair_general_offset x.Rt x.Rn x.Rt2 x.imm7 0b1#1 0b01#2) :=
        by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFC00000#32 = 0x69400000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 5 < segments.length := by
    change 5 < 9
    decide
  let arm := List.get segments[5] ⟨12, by change 12 < 46; decide⟩
  have winner : segments[5].find? (fun entry => entry.route.see == 614) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 5 0xFFC00000#32 0x69400000#32 none 614 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 5 segmentIndex none 614 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldpsw_aarch64_instrs_memory_pair_general_offset
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 10 5)
    (Sail.BitVec.slice (encode x) 15 7) (Sail.BitVec.slice (encode x) 22 1) (Sail.BitVec.slice
        (encode x) 30 2)
    { s with regs := Register.SEE.set 614 s.regs } = _
  simp only [Sail.BitVec.slice, field_imm7, field_Rt2, field_Rn, field_Rt, field_opc, field_L]

private theorem decodeBody (x : Fields) (s : State) :
    decode_ldpsw_aarch64_instrs_memory_pair_general_offset x.Rt x.Rn x.Rt2 x.imm7 0b1#1 0b01#2 s =
      pairDecodeLD (ovWB x) (ovLDP x) false "sail-inputs/15-instrs64.sail:32065.113-32065.114"
          "sail-inputs/15-instrs64.sail:32103.84-32103.85"
        "sail-inputs/15-instrs64.sail:32117.44-32117.45" true (execBody x) s := by
  rcases x with ⟨imm7, Rt2, Rn, Rt⟩
  ·
    simp (config := {decide := true}) [decode_ldpsw_aarch64_instrs_memory_pair_general_offset,
        pairDecodeLD, wbldBlock, ldpBlock, execBody, dsz, offset, tc, ovWB,
      ovLDP, undefined_MemOp, Sail.BitVec.access, Sail.BitVec.join1, Sail.Int.toNatChecked,
          Int.toNatChecked,
      natCast_bne31, natCast_beq, bind, EStateM.bind, pure, EStateM.pure] <;> rfl

private theorem exec (x : Fields) (rtU wbU wb : Bool) (u : State) (hm : MemReady u) :
    execBody x rtU wbU wb u = (pairLoadProg (dsz x) true x.Rn x.Rt x.Rt2 (offset x) false wb wbU rtU
        (tc x)).run u := by
  unfold execBody
  exact pairLoad_run (dsz x) true (by simp [dsz]) x.Rn x.Rt x.Rt2 (offset x) false wb wbU rtU (tc x)
      u hm

theorem decode_eq : EodDecodeEq form encode D [] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (ready_see form s ready), decodeBody]
  have hm := memReady_decode form.seeIndex [] (memReady_of ready)
  simp only [decodePrefix, run_setRegs, run_bumps, D]
  exact pairDecodeLD_run b _ _ _ _ _ _ true rfl _ _ _ hb hm.nRW hm.aa64el0
    (fun rtU wbU wb u hu => exec x rtU wbU wb u (memReady_regs hu hm))
end LdpswOffset

namespace LdpswPost

abbrev form : Form := .«ldpsw_aarch64_instrs_memory_pair_general_post_idx»

structure Fields where
  imm7 : BitVec 7
  Rt2 : BitVec 5
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b0110100011#10 +++ x.imm7 +++ x.Rt2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 32

/-- The scaled immediate offset. -/
def offset (x : Fields) : BitVec 64 := sign_extend x.imm7 64 <<< (2 : Int)

/-- The access is tag-checked. -/
def tc (x : Fields) : Bool := true

/-- The writeback overlaps a transfer register. -/
def ovWB (x : Fields) : Bool := ((x.Rt.toNat == x.Rn.toNat) || (x.Rt2.toNat == x.Rn.toNat)) &&
    (x.Rn.toNat != 31)

/-- The two transfer registers coincide. -/
def ovLDP (x : Fields) : Bool := x.Rt.toNat == x.Rt2.toNat

noncomputable def execBody (x : Fields) (rtU wbU wb : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_pair_general_post_idx (dsz x) .MemOp_LOAD x.Rn.toNat false (offset
      x) true rtU true
    x.Rt.toNat x.Rt2.toNat (tc x) wbU wb

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog :=
  pairOverlapLD b (ovWB x) (ovLDP x) true fun rtU wbU wb =>
    pairLoadProg (dsz x) true x.Rn x.Rt x.Rt2 (offset x) true wb wbU rtU (tc x)



private theorem field_imm7 (x : Fields) : (encode x).extractLsb' 15 7 = x.imm7 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 7 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rt2 (x : Fields) : (encode x).extractLsb' 10 5 = x.Rt2 := by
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

private theorem field_opc (x : Fields) : (encode x).extractLsb' 30 2 = 0b01#2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_L (x : Fields) : (encode x).extractLsb' 22 1 = 0b1#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xFFC00000#32 = 0x68C00000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 612
    (decode_ldpsw_aarch64_instrs_memory_pair_general_post_idx x.Rt x.Rn x.Rt2 x.imm7 0b1#1 0b01#2)
        := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFC00000#32 = 0x68C00000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 5 < segments.length := by
    change 5 < 9
    decide
  let arm := List.get segments[5] ⟨10, by change 10 < 46; decide⟩
  have winner : segments[5].find? (fun entry => entry.route.see == 612) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 5 0xFFC00000#32 0x68C00000#32 none 612 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 5 segmentIndex none 612 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldpsw_aarch64_instrs_memory_pair_general_post_idx
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 10 5)
    (Sail.BitVec.slice (encode x) 15 7) (Sail.BitVec.slice (encode x) 22 1) (Sail.BitVec.slice
        (encode x) 30 2)
    { s with regs := Register.SEE.set 612 s.regs } = _
  simp only [Sail.BitVec.slice, field_imm7, field_Rt2, field_Rn, field_Rt, field_opc, field_L]

private theorem decodeBody (x : Fields) (s : State) :
    decode_ldpsw_aarch64_instrs_memory_pair_general_post_idx x.Rt x.Rn x.Rt2 x.imm7 0b1#1 0b01#2 s =
      pairDecodeLD (ovWB x) (ovLDP x) true "sail-inputs/15-instrs64.sail:31887.113-31887.114"
          "sail-inputs/15-instrs64.sail:31925.84-31925.85"
        "sail-inputs/15-instrs64.sail:31939.44-31939.45" true (execBody x) s := by
  rcases x with ⟨imm7, Rt2, Rn, Rt⟩
  ·
    simp (config := {decide := true}) [decode_ldpsw_aarch64_instrs_memory_pair_general_post_idx,
        pairDecodeLD, wbldBlock, ldpBlock, execBody, dsz, offset, tc, ovWB,
      ovLDP, undefined_MemOp, Sail.BitVec.access, Sail.BitVec.join1, Sail.Int.toNatChecked,
          Int.toNatChecked,
      natCast_bne31, natCast_beq, bind, EStateM.bind, pure, EStateM.pure] <;> rfl

private theorem exec (x : Fields) (rtU wbU wb : Bool) (u : State) (hm : MemReady u) :
    execBody x rtU wbU wb u = (pairLoadProg (dsz x) true x.Rn x.Rt x.Rt2 (offset x) true wb wbU rtU
        (tc x)).run u := by
  unfold execBody
  exact pairLoad_run (dsz x) true (by simp [dsz]) x.Rn x.Rt x.Rt2 (offset x) true wb wbU rtU (tc x)
      u hm

theorem decode_eq : EodDecodeEq form encode D [] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (ready_see form s ready), decodeBody]
  have hm := memReady_decode form.seeIndex [] (memReady_of ready)
  simp only [decodePrefix, run_setRegs, run_bumps, D]
  exact pairDecodeLD_run b _ _ _ _ _ _ true rfl _ _ _ hb hm.nRW hm.aa64el0
    (fun rtU wbU wb u hu => exec x rtU wbU wb u (memReady_regs hu hm))
end LdpswPost

end IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairA
