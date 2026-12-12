/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiTransferCut
public import IsaWitness.Chip.GB10.St1bBiEmptyOutcome
public import IsaWitness.Std.Forms.Sve.Bytes.StoreCompleted
import IsaWitness.Chip.GB10.Ld1bInactiveMask
import IsaWitness.Chip.GB10.SveEmptyMask
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.St1bBi
open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.SimdLength IsaWitness.Std.SimdAccess
namespace IsaWitness.Chip.GB10
open UserView UserView.Decode Cycle Cycle.Proof
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000


public theorem st1bBi_finish_completed_walk (x : Fields) (vl : Nat) (s : State)
    (byte : width x = 8) (phase : CycleExecReady s) (baseOk : x.rn.toNat ≠ 31)
    (z : State) (regs : z.regs = s.regs) (ran : (finish x vl).run s = .ok () z) :
    let m := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
    let src := zValue (zt x) vl s.regs
    let addr := address x.imm4.toInt (lanes x vl) (Bytes.base x.rn s.regs)
    ∃ (y : State) (acc : AccessDescriptor), y.regs = s.regs ∧ y.mem = s.mem ∧ SveByteWriteQ y 1 acc ∧
      Completed (fun i => Mem_set (addr i) 1 acc (lowByte src (width x) i))
        ((List.range' 0 (lanes x vl)).filter fun i => Mask.active m (width x) i) y z := by
  intro m src addr
  by_cases on : Mask.anyActive m (width x) = true
  · obtain ⟨y,seed,yr,ym,_,cut⟩ := St1bBiRegistry.active_transfer_cut x vl s m rfl on (.inl baseOk)
    let d := Mem.accSVEV2 .MemOp_STORE false true (x.rn.toNat != 31) seed s.regs
    have q : SveByteWriteQ y 1 d := by
      unfold d
      rw [← yr]
      exact sveByteWriteQ_accSVEV2 y _ _ _ _
    exact ⟨y,d,yr,ym,q,(store_completed m src (width x) (lanes x vl) addr d y z).mp (cut.symm.trans ran)⟩
  · rw [byte] at on
    have empty : m = 0 := (ld1b_inactive_mask m).mp (Bool.eq_false_iff.mpr on)
    obtain ⟨t,doneEq,mem,_⟩ := St1bBiRegistry.empty_finish_safe x vl s phase (.inl baseOk) empty
    rw [ran] at doneEq
    cases doneEq
    let d := Mem.accSVEV2 .MemOp_STORE false true (x.rn.toNat != 31) (Mem.adDraw z) z.regs
    refine ⟨z,d,regs,mem,sveByteWriteQ_accSVEV2 z _ _ _ _,?_⟩
    refine (store_completed m src (width x) (lanes x vl) addr d z z).mp ?_
    rw [empty,sve_store_zero]
    rfl

end IsaWitness.Chip.GB10
