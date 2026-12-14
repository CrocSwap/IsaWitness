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

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairB

variable
  [IsaWitness.ModelIface.ModelFacts.Add.LoadStoreKits.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.LoadStoreFrames.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Add1.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Ordered.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.PairFrames.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Single.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Writeback.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescAtomicEL0.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescEL0.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part0]
  [IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part1]
  [IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]

namespace LdpswPre

abbrev form : Form := .«ldpsw_aarch64_instrs_memory_pair_general_pre_idx»

structure Fields where
  imm7 : BitVec 7
  Rt2 : BitVec 5
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b0110100111#10 +++ x.imm7 +++ x.Rt2 +++ x.Rn +++ x.Rt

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
      x) false rtU true
    x.Rt.toNat x.Rt2.toNat (tc x) wbU wb

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog :=
  pairOverlapLD b (ovWB x) (ovLDP x) true fun rtU wbU wb =>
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
  show encode x &&& 0xFFC00000#32 = 0x69C00000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 613
    (decode_ldpsw_aarch64_instrs_memory_pair_general_pre_idx x.Rt x.Rn x.Rt2 x.imm7 0b1#1 0b01#2) :=
        by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFC00000#32 = 0x69C00000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 5 < segments.length := by
    change 5 < 9
    decide
  let arm := List.get segments[5] ⟨11, by change 11 < 46; decide⟩
  have winner : segments[5].find? (fun entry => entry.route.see == 613) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 5 0xFFC00000#32 0x69C00000#32 none 613 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 5 segmentIndex none 613 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldpsw_aarch64_instrs_memory_pair_general_pre_idx
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 10 5)
    (Sail.BitVec.slice (encode x) 15 7) (Sail.BitVec.slice (encode x) 22 1) (Sail.BitVec.slice
        (encode x) 30 2)
    { s with regs := Register.SEE.set 613 s.regs } = _
  simp only [Sail.BitVec.slice, field_imm7, field_Rt2, field_Rn, field_Rt, field_opc, field_L]

private theorem decodeBody (x : Fields) (s : State) :
    decode_ldpsw_aarch64_instrs_memory_pair_general_pre_idx x.Rt x.Rn x.Rt2 x.imm7 0b1#1 0b01#2 s =
      pairDecodeLD (ovWB x) (ovLDP x) true "sail-inputs/15-instrs64.sail:31976.113-31976.114"
          "sail-inputs/15-instrs64.sail:32014.84-32014.85"
        "sail-inputs/15-instrs64.sail:32028.44-32028.45" true (execBody x) s := by
  rcases x with ⟨imm7, Rt2, Rn, Rt⟩
  ·
    simp (config := {decide := true}) [decode_ldpsw_aarch64_instrs_memory_pair_general_pre_idx,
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
end LdpswPre

namespace Stnp

abbrev form : Form := .«stnp_gen_aarch64_instrs_memory_pair_general_no_alloc»

structure Fields where
  sf : BitVec 1
  imm7 : BitVec 7
  Rt2 : BitVec 5
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  x.sf +++ 0b010100000#9 +++ x.imm7 +++ x.Rt2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := if x.sf = 1#1 then 64 else 32

/-- The scaled immediate offset. -/
def offset (x : Fields) : BitVec 64 := if x.sf = 1#1 then sign_extend x.imm7 64 <<< (3 : Int) else
    sign_extend x.imm7 64 <<< (2 : Int)

/-- The access is tag-checked. -/
def tc (x : Fields) : Bool := (x.Rn.toNat != 31)

noncomputable def execBody (x : Fields) (rtU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_pair_general_no_alloc (dsz x) .MemOp_STORE x.Rn.toNat true (offset
      x) false rtU
    x.Rt.toNat x.Rt2.toNat (tc x) false

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog :=
  ldpOverlap b false fun rtU => pairStoreNAProg (dsz x) x.Rn x.Rt x.Rt2 (offset x) rtU (tc x)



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

private theorem field_L (x : Fields) : (encode x).extractLsb' 22 1 = 0b0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0x7FC00000#32 = 0x28000000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 600
    (decode_stnp_gen_aarch64_instrs_memory_pair_general_no_alloc x.Rt x.Rn x.Rt2 x.imm7 0b0#1 (x.sf
        +++ 0b0#1)) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0x7FC00000#32 = 0x28000000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 4 < segments.length := by
    change 4 < 9
    decide
  let arm := List.get segments[4] ⟨24, by change 24 < 26; decide⟩
  have winner : segments[4].find? (fun entry => entry.route.see == 600) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 4 0x7FC00000#32 0x28000000#32 none 600 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 4 segmentIndex none 600 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_stnp_gen_aarch64_instrs_memory_pair_general_no_alloc
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 10 5)
    (Sail.BitVec.slice (encode x) 15 7) (Sail.BitVec.slice (encode x) 22 1) (Sail.BitVec.slice
        (encode x) 30 2)
    { s with regs := Register.SEE.set 600 s.regs } = _
  simp only [Sail.BitVec.slice, field_sf, field_imm7, field_Rt2, field_Rn, field_Rt, field_opc,
      field_L]

private theorem decodeBody (x : Fields) (s : State) :
    decode_stnp_gen_aarch64_instrs_memory_pair_general_no_alloc x.Rt x.Rn x.Rt2 x.imm7 0b0#1 (x.sf
        +++ 0b0#1) s =
      pairDecodeNA false "sail-inputs/15-instrs64.sail:30970.84-30970.85"
          "sail-inputs/15-instrs64.sail:30984.44-30984.45" true (execBody x) s := by
  rcases x with ⟨sf, imm7, Rt2, Rn, Rt⟩
  rcases bit1_cases sf with rfl | rfl <;>
    simp (config := {decide := true}) [decode_stnp_gen_aarch64_instrs_memory_pair_general_no_alloc,
        pairDecodeNA, ldpBlock, execBody, dsz, offset, tc,
      undefined_MemOp, Sail.BitVec.access, Sail.BitVec.join1, Sail.Int.toNatChecked,
          Int.toNatChecked,
      natCast_bne31, natCast_beq, bind, EStateM.bind, pure, EStateM.pure] <;> rfl

private theorem exec (x : Fields) (rtU : Bool) (u : State) (hm : MemReady u) :
    execBody x rtU u = (pairStoreNAProg (dsz x) x.Rn x.Rt x.Rt2 (offset x) rtU (tc x)).run u := by
  unfold execBody
  exact pairStoreNA_run (dsz x) (by unfold dsz; split <;> simp) x.Rn x.Rt x.Rt2 (offset x) rtU (tc
      x) u hm

theorem decode_eq : EodDecodeEq form encode D [] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (ready_see form s ready), decodeBody]
  have hm := memReady_decode form.seeIndex [] (memReady_of ready)
  simp only [decodePrefix, run_setRegs, run_bumps, D]
  exact pairDecodeNA_run b _ _ _ true rfl _ _ _ hb hm.nRW hm.aa64el0 (fun rtU u hu => exec x rtU u
      (memReady_regs hu hm))
end Stnp

namespace StpOffset

abbrev form : Form := .«stp_gen_aarch64_instrs_memory_pair_general_offset»

structure Fields where
  sf : BitVec 1
  imm7 : BitVec 7
  Rt2 : BitVec 5
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  x.sf +++ 0b010100100#9 +++ x.imm7 +++ x.Rt2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := if x.sf = 1#1 then 64 else 32

/-- The scaled immediate offset. -/
def offset (x : Fields) : BitVec 64 := if x.sf = 1#1 then sign_extend x.imm7 64 <<< (3 : Int) else
    sign_extend x.imm7 64 <<< (2 : Int)

/-- The access is tag-checked. -/
def tc (x : Fields) : Bool := (x.Rn.toNat != 31)

/-- The writeback overlaps a transfer register. -/
def ovST (x : Fields) : Bool := false

noncomputable def execBody (x : Fields) (rtU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_pair_general_post_idx (dsz x) .MemOp_STORE x.Rn.toNat false (offset
      x) false rtU false
    x.Rt.toNat x.Rt2.toNat (tc x) false false

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog :=
  wbOverlapST b (ovST x) fun rtU =>
    pairStoreProg (dsz x) x.Rn x.Rt x.Rt2 (offset x) false false false rtU (tc x)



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

private theorem field_L (x : Fields) : (encode x).extractLsb' 22 1 = 0b0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0x7FC00000#32 = 0x29000000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 617
    (decode_stp_gen_aarch64_instrs_memory_pair_general_offset x.Rt x.Rn x.Rt2 x.imm7 0b0#1 (x.sf +++
        0b0#1)) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0x7FC00000#32 = 0x29000000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 5 < segments.length := by
    change 5 < 9
    decide
  let arm := List.get segments[5] ⟨15, by change 15 < 46; decide⟩
  have winner : segments[5].find? (fun entry => entry.route.see == 617) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 5 0x7FC00000#32 0x29000000#32 none 617 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 5 segmentIndex none 617 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_stp_gen_aarch64_instrs_memory_pair_general_offset
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 10 5)
    (Sail.BitVec.slice (encode x) 15 7) (Sail.BitVec.slice (encode x) 22 1) (Sail.BitVec.slice
        (encode x) 30 2)
    { s with regs := Register.SEE.set 617 s.regs } = _
  simp only [Sail.BitVec.slice, field_sf, field_imm7, field_Rt2, field_Rn, field_Rt, field_opc,
      field_L]

private theorem decodeBody (x : Fields) (s : State) :
    decode_stp_gen_aarch64_instrs_memory_pair_general_offset x.Rt x.Rn x.Rt2 x.imm7 0b0#1 (x.sf +++
        0b0#1) s =
      wbDecodeST (ovST x) "sail-inputs/15-instrs64.sail:32351.107-32351.108" (execBody x) s := by
  rcases x with ⟨sf, imm7, Rt2, Rn, Rt⟩
  rcases bit1_cases sf with rfl | rfl <;>
    simp (config := {decide := true}) [decode_stp_gen_aarch64_instrs_memory_pair_general_offset,
        wbDecodeST, execBody, dsz, offset, tc, ovST,
      undefined_MemOp, Sail.BitVec.access, Sail.BitVec.join1, Sail.Int.toNatChecked,
          Int.toNatChecked,
      natCast_bne31, natCast_beq, bind, EStateM.bind, pure, EStateM.pure, ArmFull.assert,
          PreSail.assert] <;> rfl

private theorem exec (x : Fields) (rtU : Bool) (u : State) (hm : MemReady u) :
    execBody x rtU u = (pairStoreProg (dsz x) x.Rn x.Rt x.Rt2 (offset x) false false false rtU (tc
        x)).run u := by
  unfold execBody
  exact pairStore_run (dsz x) (by unfold dsz; split <;> simp) x.Rn x.Rt x.Rt2 (offset x) false false
      false rtU (tc x) u hm

theorem decode_eq : EodDecodeEq form encode D [] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (ready_see form s ready), decodeBody]
  have hm := memReady_decode form.seeIndex [] (memReady_of ready)
  simp only [decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeST_run b _ _ _ _ _ hb hm.nRW hm.aa64el0 (fun rtU u hu => exec x rtU u (memReady_regs
      hu hm))
end StpOffset

namespace StpPost

abbrev form : Form := .«stp_gen_aarch64_instrs_memory_pair_general_post_idx»

structure Fields where
  sf : BitVec 1
  imm7 : BitVec 7
  Rt2 : BitVec 5
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  x.sf +++ 0b010100010#9 +++ x.imm7 +++ x.Rt2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := if x.sf = 1#1 then 64 else 32

/-- The scaled immediate offset. -/
def offset (x : Fields) : BitVec 64 := if x.sf = 1#1 then sign_extend x.imm7 64 <<< (3 : Int) else
    sign_extend x.imm7 64 <<< (2 : Int)

/-- The access is tag-checked. -/
def tc (x : Fields) : Bool := true

/-- The writeback overlaps a transfer register. -/
def ovST (x : Fields) : Bool := ((x.Rt.toNat == x.Rn.toNat) || (x.Rt2.toNat == x.Rn.toNat)) &&
    (x.Rn.toNat != 31)

noncomputable def execBody (x : Fields) (rtU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_pair_general_post_idx (dsz x) .MemOp_STORE x.Rn.toNat false (offset
      x) true rtU false
    x.Rt.toNat x.Rt2.toNat (tc x) false true

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog :=
  wbOverlapST b (ovST x) fun rtU =>
    pairStoreProg (dsz x) x.Rn x.Rt x.Rt2 (offset x) true true false rtU (tc x)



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

private theorem field_L (x : Fields) : (encode x).extractLsb' 22 1 = 0b0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0x7FC00000#32 = 0x28800000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 615
    (decode_stp_gen_aarch64_instrs_memory_pair_general_post_idx x.Rt x.Rn x.Rt2 x.imm7 0b0#1 (x.sf
        +++ 0b0#1)) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0x7FC00000#32 = 0x28800000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 5 < segments.length := by
    change 5 < 9
    decide
  let arm := List.get segments[5] ⟨13, by change 13 < 46; decide⟩
  have winner : segments[5].find? (fun entry => entry.route.see == 615) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 5 0x7FC00000#32 0x28800000#32 none 615 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 5 segmentIndex none 615 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_stp_gen_aarch64_instrs_memory_pair_general_post_idx
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 10 5)
    (Sail.BitVec.slice (encode x) 15 7) (Sail.BitVec.slice (encode x) 22 1) (Sail.BitVec.slice
        (encode x) 30 2)
    { s with regs := Register.SEE.set 615 s.regs } = _
  simp only [Sail.BitVec.slice, field_sf, field_imm7, field_Rt2, field_Rn, field_Rt, field_opc,
      field_L]

private theorem decodeBody (x : Fields) (s : State) :
    decode_stp_gen_aarch64_instrs_memory_pair_general_post_idx x.Rt x.Rn x.Rt2 x.imm7 0b0#1 (x.sf
        +++ 0b0#1) s =
      wbDecodeST (ovST x) "sail-inputs/15-instrs64.sail:32173.107-32173.108" (execBody x) s := by
  rcases x with ⟨sf, imm7, Rt2, Rn, Rt⟩
  have ho : ovST ⟨sf, imm7, Rt2, Rn, Rt⟩ = decide ((Rt.toNat = Rn.toNat ∨ Rt2.toNat = Rn.toNat) ∧
      ¬Rn.toNat = 31) := by
    unfold ovST; rw [Bool.eq_iff_iff]; simp
  by_cases hP : (Rt.toNat = Rn.toNat ∨ Rt2.toNat = Rn.toNat) ∧ ¬Rn.toNat = 31
  · rw [decide_eq_true hP] at ho
    have hq := eq_true hP
    rcases bit1_cases sf with rfl | rfl <;>
      simp (config := {decide := true}) [decode_stp_gen_aarch64_instrs_memory_pair_general_post_idx,
          wbDecodeST, execBody, dsz, offset, tc, ho, hq,
        undefined_MemOp, Sail.BitVec.access, Sail.BitVec.join1, Sail.Int.toNatChecked,
            Int.toNatChecked,
        natCast_bne31, natCast_beq, bind, EStateM.bind, pure, EStateM.pure, ArmFull.assert,
            PreSail.assert] <;> rfl
  · rw [decide_eq_false hP] at ho
    have hq := eq_false hP
    rcases bit1_cases sf with rfl | rfl <;>
      simp (config := {decide := true}) [decode_stp_gen_aarch64_instrs_memory_pair_general_post_idx,
          wbDecodeST, execBody, dsz, offset, tc, ho, hq,
        undefined_MemOp, Sail.BitVec.access, Sail.BitVec.join1, Sail.Int.toNatChecked,
            Int.toNatChecked,
        natCast_bne31, natCast_beq, bind, EStateM.bind, pure, EStateM.pure, ArmFull.assert,
            PreSail.assert] <;> rfl

private theorem exec (x : Fields) (rtU : Bool) (u : State) (hm : MemReady u) :
    execBody x rtU u = (pairStoreProg (dsz x) x.Rn x.Rt x.Rt2 (offset x) true true false rtU (tc
        x)).run u := by
  unfold execBody
  exact pairStore_run (dsz x) (by unfold dsz; split <;> simp) x.Rn x.Rt x.Rt2 (offset x) true true
      false rtU (tc x) u hm

theorem decode_eq : EodDecodeEq form encode D [] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (ready_see form s ready), decodeBody]
  have hm := memReady_decode form.seeIndex [] (memReady_of ready)
  simp only [decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeST_run b _ _ _ _ _ hb hm.nRW hm.aa64el0 (fun rtU u hu => exec x rtU u (memReady_regs
      hu hm))
end StpPost

namespace StpPre

abbrev form : Form := .«stp_gen_aarch64_instrs_memory_pair_general_pre_idx»

structure Fields where
  sf : BitVec 1
  imm7 : BitVec 7
  Rt2 : BitVec 5
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  x.sf +++ 0b010100110#9 +++ x.imm7 +++ x.Rt2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := if x.sf = 1#1 then 64 else 32

/-- The scaled immediate offset. -/
def offset (x : Fields) : BitVec 64 := if x.sf = 1#1 then sign_extend x.imm7 64 <<< (3 : Int) else
    sign_extend x.imm7 64 <<< (2 : Int)

/-- The access is tag-checked. -/
def tc (x : Fields) : Bool := true

/-- The writeback overlaps a transfer register. -/
def ovST (x : Fields) : Bool := ((x.Rt.toNat == x.Rn.toNat) || (x.Rt2.toNat == x.Rn.toNat)) &&
    (x.Rn.toNat != 31)

noncomputable def execBody (x : Fields) (rtU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_pair_general_post_idx (dsz x) .MemOp_STORE x.Rn.toNat false (offset
      x) false rtU false
    x.Rt.toNat x.Rt2.toNat (tc x) false true

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog :=
  wbOverlapST b (ovST x) fun rtU =>
    pairStoreProg (dsz x) x.Rn x.Rt x.Rt2 (offset x) false true false rtU (tc x)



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

private theorem field_L (x : Fields) : (encode x).extractLsb' 22 1 = 0b0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0x7FC00000#32 = 0x29800000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 616
    (decode_stp_gen_aarch64_instrs_memory_pair_general_pre_idx x.Rt x.Rn x.Rt2 x.imm7 0b0#1 (x.sf
        +++ 0b0#1)) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0x7FC00000#32 = 0x29800000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 5 < segments.length := by
    change 5 < 9
    decide
  let arm := List.get segments[5] ⟨14, by change 14 < 46; decide⟩
  have winner : segments[5].find? (fun entry => entry.route.see == 616) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 5 0x7FC00000#32 0x29800000#32 none 616 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 5 segmentIndex none 616 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_stp_gen_aarch64_instrs_memory_pair_general_pre_idx
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 10 5)
    (Sail.BitVec.slice (encode x) 15 7) (Sail.BitVec.slice (encode x) 22 1) (Sail.BitVec.slice
        (encode x) 30 2)
    { s with regs := Register.SEE.set 616 s.regs } = _
  simp only [Sail.BitVec.slice, field_sf, field_imm7, field_Rt2, field_Rn, field_Rt, field_opc,
      field_L]

private theorem decodeBody (x : Fields) (s : State) :
    decode_stp_gen_aarch64_instrs_memory_pair_general_pre_idx x.Rt x.Rn x.Rt2 x.imm7 0b0#1 (x.sf +++
        0b0#1) s =
      wbDecodeST (ovST x) "sail-inputs/15-instrs64.sail:32262.107-32262.108" (execBody x) s := by
  rcases x with ⟨sf, imm7, Rt2, Rn, Rt⟩
  have ho : ovST ⟨sf, imm7, Rt2, Rn, Rt⟩ = decide ((Rt.toNat = Rn.toNat ∨ Rt2.toNat = Rn.toNat) ∧
      ¬Rn.toNat = 31) := by
    unfold ovST; rw [Bool.eq_iff_iff]; simp
  by_cases hP : (Rt.toNat = Rn.toNat ∨ Rt2.toNat = Rn.toNat) ∧ ¬Rn.toNat = 31
  · rw [decide_eq_true hP] at ho
    have hq := eq_true hP
    rcases bit1_cases sf with rfl | rfl <;>
      simp (config := {decide := true}) [decode_stp_gen_aarch64_instrs_memory_pair_general_pre_idx,
          wbDecodeST, execBody, dsz, offset, tc, ho, hq,
        undefined_MemOp, Sail.BitVec.access, Sail.BitVec.join1, Sail.Int.toNatChecked,
            Int.toNatChecked,
        natCast_bne31, natCast_beq, bind, EStateM.bind, pure, EStateM.pure, ArmFull.assert,
            PreSail.assert] <;> rfl
  · rw [decide_eq_false hP] at ho
    have hq := eq_false hP
    rcases bit1_cases sf with rfl | rfl <;>
      simp (config := {decide := true}) [decode_stp_gen_aarch64_instrs_memory_pair_general_pre_idx,
          wbDecodeST, execBody, dsz, offset, tc, ho, hq,
        undefined_MemOp, Sail.BitVec.access, Sail.BitVec.join1, Sail.Int.toNatChecked,
            Int.toNatChecked,
        natCast_bne31, natCast_beq, bind, EStateM.bind, pure, EStateM.pure, ArmFull.assert,
            PreSail.assert] <;> rfl

private theorem exec (x : Fields) (rtU : Bool) (u : State) (hm : MemReady u) :
    execBody x rtU u = (pairStoreProg (dsz x) x.Rn x.Rt x.Rt2 (offset x) false true false rtU (tc
        x)).run u := by
  unfold execBody
  exact pairStore_run (dsz x) (by unfold dsz; split <;> simp) x.Rn x.Rt x.Rt2 (offset x) false true
      false rtU (tc x) u hm

theorem decode_eq : EodDecodeEq form encode D [] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (ready_see form s ready), decodeBody]
  have hm := memReady_decode form.seeIndex [] (memReady_of ready)
  simp only [decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeST_run b _ _ _ _ _ hb hm.nRW hm.aa64el0 (fun rtU u hu => exec x rtU u (memReady_regs
      hu hm))
end StpPre

end IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairB
