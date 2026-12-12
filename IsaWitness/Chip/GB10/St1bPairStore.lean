/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.St1bPairGate
import all IsaWitness.Chip.GB10.St1bRegistryGate
public import IsaWitness.Chip.GB10.Ld1bRegistryGate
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
namespace IsaWitness.Chip.GB10.St1bRegistry.Pair
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000

private theorem store_access (d : State) (init : BitVec 128) (orig : BitVec 64)
    (hx : Bytes.base fields.rn d.regs = 4092#64)
    (hz0 : zValue (zt fields) 128 d.regs = 0xcd00ab#128) :
    ∃ (u : State) (acc : AccessDescriptor), u.regs = d.regs ∧ u.mem = d.mem ∧
      u.events = d.events ∧ SveByteWriteQ u 1 acc ∧ (access fields 5#16 init orig).run d =
        (store 5#16 0xcd00ab#128 8 16 (address 0 16 4092#64) acc).run u := by
  let a := skipState (Mem.accVectorSites d.regs) (bumpState 769 d)
  let ss := lengthSites (streaming a.regs) a.regs
  let u := BtiStep.bumpsState ss a
  have ar : a.regs = d.regs := BtiStep.bumpsState_regs _ _
  have ur : u.regs = d.regs := (BtiStep.bumpsState_regs ss a).trans ar
  have ma := Ld1bRegistry.bumps_mem (Mem.accVectorSites d.regs) (bumpState 769 d)
  have mu := Ld1bRegistry.bumps_mem ss a
  let acc := Mem.accSVEV2 .MemOp_STORE false true true (Mem.adDraw d) d.regs
  have hq : SveByteWriteQ u 1 acc := by
    unfold acc
    rw [← ur]
    exact sveByteWriteQ_accSVEV2 u false true true _
  refine ⟨u,acc,ur,mu.1.trans ma.1,mu.2.trans ma.2,hq,?_⟩
  have hb : Bytes.base fields.rn a.regs = 4092#64 := by rw [ar]; exact hx
  have hz : zValue (zt fields) 128 a.regs = 0xcd00ab#128 := by rw [ar]; exact hz0
  rw [access,Mem.accSVEProgV2_run]
  have act : Mask.anyActive 5#16 (width fields) = true := by decide
  simp only [selectBase,act,Bool.not_true,Bool.false_eq_true,ite_false]
  change (Prog.peek (Bytes.base fields.rn) (fun b =>
    readSized (zValue (zt fields) 128) (transfer fields 5#16 acc b))).run a = _
  rw [Prog.run_peek,hb,Bytes.readSized_run]
  change (transfer fields 5#16 acc 4092#64 (zValue (zt fields) 128 a.regs)).run u = _
  rw [hz]
  rfl

private theorem finish_to_store (s : State)
    (hp : pValue (pg fields) 16 s.regs = 5#16)
    (hx : Bytes.base fields.rn s.regs = 4092#64)
    (hz0 : zValue (zt fields) 128 s.regs = 0xcd00ab#128) :
    ∃ (u : State) (acc : AccessDescriptor), u.regs = s.regs ∧ u.mem = s.mem ∧
      u.events = s.events ∧ SveByteWriteQ u 1 acc ∧ (finish fields 128).run s =
        (store 5#16 0xcd00ab#128 8 16 (address 0 16 4092#64) acc).run u := by
  let t := bumpState 6698 s
  let ks := lengthSites (streaming t.regs) t.regs
  let r := BtiStep.bumpsState ks t
  let d := bumpState 6699 r
  have dr : d.regs = s.regs := BtiStep.bumpsState_regs ks t
  have ms := Ld1bRegistry.bumps_mem ks t
  obtain ⟨orig,ho⟩ := undef_pure (.bits 64) trivial (nextLabel 6698 s) t
  obtain ⟨init,hi⟩ := undef_pure (.bits 128) trivial (nextLabel 6699 r) d
  obtain ⟨u, acc, ur, um, ue, hq, he⟩ := store_access d init orig
    (by rw [dr]; exact hx) (by rw [dr]; exact hz0)
  refine ⟨u, acc, ur.trans dr, um.trans ms.1, ue.trans ms.2, hq, ?_⟩
  have mask : pValue (pg fields) 16 t.regs = 5#16 := by
    change pValue (pg fields) 16 s.regs = _
    exact hp
  unfold finish
  rw [Prog.run_choose,ho]
  change (readSized (pValue (pg fields) 16) (fun v => .choose 6699 (.bits 128)
    (fun j => access fields v j orig))).run t = _
  rw [Bytes.readSized_run,mask,Prog.run_choose]
  simp only [d, r, ks] at hi
  rw [hi]
  exact he

private theorem decoded_to_store :
    ∃ (u : State) (acc : AccessDescriptor),
      u.regs = dispatched.regs ∧ u.mem = start.mem ∧
      u.events = start.events ∧ SveByteWriteQ u 1 acc ∧
      ∀ (real : Type) [SailReal real] (pc : Int),
        (__DecodeA64 (real := real) pc query.word : SailM Unit) start =
        (store 5#16 0xcd00ab#128 8 16 (address 0 16 4092#64) acc).run u := by
  obtain ⟨s,sr,sm,se,go⟩ := to_finish
  have hp : pValue (pg fields) 16 s.regs = 5#16 := by rw [sr]; decide +kernel
  have hx : Bytes.base fields.rn s.regs = 4092#64 := by rw [sr]; decide +kernel
  have hz : zValue (zt fields) 128 s.regs = 0xcd00ab#128 := by rw [sr]; decide +kernel
  obtain ⟨u, acc, ur, um, ue, hq, runStore⟩ := finish_to_store s hp hx hz
  exact ⟨u,acc,ur.trans sr,um.trans sm,ue.trans se,hq,fun real _ pc => (go real pc).trans runStore⟩

end IsaWitness.Chip.GB10.St1bRegistry.Pair
