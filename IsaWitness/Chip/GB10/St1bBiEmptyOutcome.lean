/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveEmptyBase
public import IsaWitness.Std.Forms.Sve.St1bBi.Body
public import IsaWitness.Chip.GB10.SveEmptyMask
import IsaWitness.Chip.GB10.St1bBrGate
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.VectorCycleReady
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.Bytes.ReadRun
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Kit.Memory.Internal.AccDescSVEAll
import all IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Std.Base.Schema.Defs
import IsaWitness.Std.Base.Draw

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.St1bBi
open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.SimdLength IsaWitness.Std.SimdAccess
open IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10.St1bBiRegistry
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000
@[expose] public def predicateSize (vl : Nat) : Nat := Sail.Int.toNatChecked (Int.ediv vl 8)

open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode

/-- The inactive walk leaves memory and the event log unchanged at every length. -/
public theorem empty_finish_safe (x : Fields) (vl : Nat) (s : State) (phase : CycleExecReady s)
    (baseReg : x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false) (mask : pValue (pg x) (predicateSize vl) s.regs = (0 : BitVec (predicateSize vl))) :
    ∃ z : State, (finish x vl).run s = .ok () z ∧ z.mem = s.mem ∧ z.events = s.events ∧
      CycleExecReady z := by
  let m := (0 : BitVec (predicateSize vl))
  let t := bumpState 6698 s
  let ks := lengthSites (streaming t.regs) t.regs
  let r := BtiStep.bumpsState ks t
  let d := bumpState 6699 r
  let u := skipState (Mem.accVectorSites d.regs) (bumpState 769 d)
  have ms := St1bBrRegistry.bumps_mem ks t
  have mu := St1bBrRegistry.bumps_mem (Mem.accVectorSites d.regs) (bumpState 769 d)
  obtain ⟨orig,ho⟩ := undef_pure (.bits 64) trivial (nextLabel 6698 s) t
  obtain ⟨init,hi⟩ := undef_pure (.bits vl) trivial (nextLabel 6699 r) d
  let acc := Mem.accSVEV2 .MemOp_STORE false true (x.rn.toNat != 31) (Mem.adDraw d) d.regs
  have ur : u.regs = s.regs := (BtiStep.bumpsState_regs _ _).trans (BtiStep.bumpsState_regs ks t)
  let idle := transfer x m acc orig init
  let fetch := Prog.peek (Bytes.base x.rn) fun ptr => readSized (zValue (zt x) vl) (transfer x m acc ptr)
  have safe : x.rn.toNat ≠ 31 ∨ LdstKit.spBad u.regs = false := by rw [ur]; exact baseReg
  obtain ⟨v,vr,vm,ve,go⟩ := sve_empty_base x.rn idle fetch u safe
  refine ⟨v,?_,vm.trans (mu.1.trans ms.1),ve.trans (mu.2.trans ms.2),
    Decode.cycleExecReady_sameRegs (vr.trans ur) phase⟩
  have pm : pValue (pg x) (predicateSize vl) t.regs = m := mask
  unfold finish
  rw [Prog.run_choose,ho]
  change (readSized (pValue (pg x) (predicateSize vl)) (fun v => .choose 6699 (.bits vl)
    (fun j => access x v j orig))).run t = _
  rw [Bytes.readSized_run,pm,Prog.run_choose]
  simp only [d, r, ks] at hi
  rw [hi]
  change (access x m init orig).run d = _
  rw [access,Mem.accSVEProgV2_run]
  have off : Mask.anyActive m (width x) = false := sve_anyActive_zero _ _
  rw [off]
  apply go.trans
  unfold idle transfer m
  rw [sve_store_zero]
  rfl

end IsaWitness.Chip.GB10.St1bBiRegistry
