/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintOk.Ok15Debug
import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintOk.OkInvTactic
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-! # MemWriteOk15: strict 19-location OK-path frame for `Mem_set` / `Mem_set__1` / `Mem_set__2` -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Core.SuccessFrame

namespace IsaWitness.Std.Mem.CallFootprintOk
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.Mem.CallFootprintOk.occLabel_out15,\
   IsaWitness.Std.Mem.CallFootprintOk.writeReg_RC_out15,\
   IsaWitness.Std.Mem.CallFootprintOk.writeReg_SPESampleOpType_out15,\
   IsaWitness.Std.Mem.CallFootprintOk.writeReg_bBitVec_2_out15,\
   IsaWitness.Std.Mem.CallFootprintOk.writeReg_bBitVec_8_out15,\
   IsaWitness.Std.Mem.CallFootprintOk.writeReg_bBitVec_32_out15,\
   IsaWitness.Std.Mem.CallFootprintOk.writeReg_bBitVec_64_out15,\
   IsaWitness.Std.Mem.CallFootprintOk.writeReg_bBool_out15,\
   IsaWitness.Std.Mem.CallFootprintOk.writeReg_bOpt_out15,\
   IsaWitness.Std.Mem.CallFootprintOk.writeReg_bVec64_32_out15,\
   IsaWitness.Std.Mem.CallFootprintOk.writeReg_bVecBool_32_out15,\
   IsaWitness.Std.Mem.CallFootprintOk.abort_out15,\
   IsaWitness.Std.Mem.CallFootprintOk.a32Abort_out15,\
   IsaWitness.Std.Mem.CallFootprintOk.takeExc_out15,\
   IsaWitness.Std.Mem.CallFootprintOk.failTx_out15,\
   IsaWitness.Std.Mem.CallFootprintOk.paMax_out15,\
   IsaWitness.Std.Mem.CallFootprintOk.blockBbm_out15,\
   IsaWitness.Std.Mem.CallFootprintOk.gpc_out15"

source_success_projection_frame physMemWrite_out15 :
  fun (ad : AddressDescriptor) (sz : Nat) (acc : AccessDescriptor)
      (ti : Option TranslationInfo) (v : BitVec (8 * sz)) =>
    PhysMemWrite ad sz acc ti v using memOutside15

source_success_projection_frame handleExtWriteAbort_out15 :
  fun (st : PhysMemRetStatus) (ad : AddressDescriptor) (sz : Int) (acc : AccessDescriptor) =>
    HandleExternalWriteAbort st ad sz acc using memOutside15

theorem memSingleSet1_out15_okInv {s₀ : State}
    (hb : s₀.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hw : s₀.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hc : s₀.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1)
    (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (aligned ispair : Bool)
    (v : BitVec (sz * 8)) :
    OkInv (Out15Eq s₀) (AArch64_MemSingle_set__1 va sz acc aligned ispair v) := by
  unfold AArch64_MemSingle_set__1
  ok_inv [occLabel_out15, translate_out15_okInv hb hw hc, abort_out15, a32Abort_out15,
    takeExc_out15, failTx_out15, accessIsTagChecked_out15, checkTag_out15, tagCheckFault_out15,
    memHasTx_out15, speSampleLS_out15, physMemWrite_out15, handleExtWriteAbort_out15,
    alignFault_out15, haveLSE2_out15, haveMTE2_out15, haveTME_out15,
    allInAlignedQty_out15, undefPMRS_out15, constrainBool_out15, impdefBool_out15]

theorem memSingleSet_out15_okInv {s₀ : State}
    (hb : s₀.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hw : s₀.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hc : s₀.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1)
    (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (aligned : Bool)
    (v : BitVec (sz * 8)) :
    OkInv (Out15Eq s₀) (AArch64_MemSingle_set va sz acc aligned v) := by
  unfold AArch64_MemSingle_set
  ok_inv [occLabel_out15, memSingleSet1_out15_okInv hb hw hc]

theorem memSet2_out15_okInv {s₀ : State}
    (hb : s₀.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hw : s₀.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hc : s₀.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1)
    (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (ispair hi : Bool)
    (v : BitVec (sz * 8)) :
    OkInv (Out15Eq s₀) (Mem_set__2 va sz acc ispair hi v) := by
  unfold Mem_set__2
  ok_inv [occLabel_out15, memSingleSet1_out15_okInv hb hw hc, memSingleSet_out15_okInv hb hw hc,
    abort_out15, alignFault_out15, bigEndian_out15, unalignedFaults_out15,
    haveLSE2_out15, allInAlignedQty_out15, undefConstraint_out15]

theorem memSet_out15_okInv {s₀ : State}
    (hb : s₀.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hw : s₀.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hc : s₀.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1)
    (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (v : BitVec (sz * 8)) :
    OkInv (Out15Eq s₀) (Mem_set va sz acc v) := by
  unfold Mem_set
  ok_inv [occLabel_out15, memSet2_out15_okInv hb hw hc]

theorem memSetP_out15_okInv {s₀ : State}
    (hb : s₀.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hw : s₀.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hc : s₀.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1)
    (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (ispair : Bool)
    (v : BitVec (sz * 8)) :
    OkInv (Out15Eq s₀) (Mem_set__1 va sz acc ispair v) := by
  unfold Mem_set__1
  ok_inv [occLabel_out15, memSet2_out15_okInv hb hw hc]

omit hMF in
private theorem agree_of_out15_w {s t : State} (hout : Out15Eq s t)
    (l : Loc) (havoid : ∀ x ∈ memReadOkWrites15, x.overlaps l = false) :
    Agree [l] s.regs t.regs := by
  intro l' hl'
  simp only [List.mem_singleton] at hl'; subst hl'
  have hcopy : l'.copy t.regs default = l'.copy s.regs default := congrFun hout ⟨l', havoid⟩
  calc l'.copy s.regs t.regs
      = l'.copy (l'.copy s.regs default) t.regs :=
          (IsaWitness.Std.UserView.LocAlg.copy_src l' s.regs default _).symm
    _ = l'.copy (l'.copy t.regs default) t.regs := by rw [hcopy]
    _ = l'.copy t.regs t.regs := IsaWitness.Std.UserView.LocAlg.copy_src l' _ default _
    _ = t.regs := IsaWitness.Std.UserView.LocAlg.copy_self l' _

/-- OK-path register frame for `Mem_set` with the strict 19-location footprint
`memReadOkWrites15` (disjoint from `cfgLocs`, `avoidLocs`, `rebuildAvoid`). -/
theorem memWrite_ok15_agree (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor)
    (v : BitVec (sz * 8)) (s t : State) (u : Unit)
    (hbp : s.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hwp : s.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hcb : s.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1)
    (hok : Mem_set va sz acc v s = .ok u t)
    (l : Loc) (havoid : ∀ x ∈ memReadOkWrites15, x.overlaps l = false) :
    Agree [l] s.regs t.regs :=
  agree_of_out15_w (memSet_out15_okInv hbp hwp hcb va sz acc v s u t rfl hok) l havoid

/-- OK-path register frame for `Mem_set__1` with the strict 19-location footprint
`memReadOkWrites15` (disjoint from `cfgLocs`, `avoidLocs`, `rebuildAvoid`). -/
theorem memWriteP_ok15_agree (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (ispair : Bool)
    (v : BitVec (sz * 8)) (s t : State) (u : Unit)
    (hbp : s.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hwp : s.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hcb : s.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1)
    (hok : Mem_set__1 va sz acc ispair v s = .ok u t)
    (l : Loc) (havoid : ∀ x ∈ memReadOkWrites15, x.overlaps l = false) :
    Agree [l] s.regs t.regs :=
  agree_of_out15_w (memSetP_out15_okInv hbp hwp hcb va sz acc ispair v s u t rfl hok) l havoid

/-- OK-path register frame for `Mem_set__2` with the strict 19-location footprint
`memReadOkWrites15` (disjoint from `cfgLocs`, `avoidLocs`, `rebuildAvoid`). -/
theorem memWritePO_ok15_agree (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor)
    (ispair hi : Bool) (v : BitVec (sz * 8)) (s t : State) (u : Unit)
    (hbp : s.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hwp : s.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hcb : s.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1)
    (hok : Mem_set__2 va sz acc ispair hi v s = .ok u t)
    (l : Loc) (havoid : ∀ x ∈ memReadOkWrites15, x.overlaps l = false) :
    Agree [l] s.regs t.regs :=
  agree_of_out15_w (memSet2_out15_okInv hbp hwp hcb va sz acc ispair hi v s u t rfl hok) l havoid

end IsaWitness.Std.Mem.CallFootprintOk
