/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBrSparseGate
import all IsaWitness.Chip.GB10.St1bBrReady
import all IsaWitness.Chip.GB10.St1bBrSparseGate
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Forms.Sve.Write.Predicate
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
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
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.St1bBr
open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.SimdLength IsaWitness.Std.SimdAccess
open IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10.St1bBrRegistry.Sparse
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000
public section

private theorem mask_value (m : BitVec 16) (b : BitVec 64) :
    pValue (pg fields) 16 (dispatched m b).regs = m := by
  have get : (dispatched m b).regs._P[pg fields] = m.zeroExtend 256 := by
    change (CntbRegistry.start.regs._P.set (0 : Fin 16) (m.zeroExtend 256))[0] = _
    simp
  unfold pValue
  rw [get]
  change Sail.BitVec.castWidth (Sail.BitVec.extractLsb (m.zeroExtend 256) 15 0) = m
  simp [Sail.BitVec.castWidth,Sail.BitVec.extractLsb]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb] <;> omega

/-- All draws and control checks through the first lane. The cut is taken
before any memory operation and retains the original memory and event log. -/
theorem active_to_store (m : BitVec 16) (b : BitVec 64) (act : Mask.anyActive m 8 = true) :
    ∃ (u : State) (acc : AccessDescriptor),
      u.regs = (dispatched m b).regs ∧ u.mem = (start m b).mem ∧
      u.events = (start m b).events ∧ SveByteWriteQ u 1 acc ∧
      ∀ (real : Type) [SailReal real] (pc : Int),
        (__DecodeA64 (real := real) pc query.word : SailM Unit) (start m b) =
        (store m 0xab#128 8 16 (address (b,b)) acc).run u := by
  obtain ⟨s,sr,sm,se,go⟩ := to_finish m b
  let t := bumpState 6550 s
  let ks := lengthSites (streaming t.regs) t.regs
  let r := BtiStep.bumpsState ks t
  let i := bumpState 6551 r
  let d := bumpState 6552 i
  let a := skipState (Mem.accVectorSites d.regs) (bumpState 769 d)
  have dr : d.regs = (dispatched m b).regs := (BtiStep.bumpsState_regs ks t).trans sr
  have ar : a.regs = d.regs := BtiStep.bumpsState_regs _ _
  have ms := bumps_mem ks t
  have mu := bumps_mem (Mem.accVectorSites d.regs) (bumpState 769 d)
  obtain ⟨orig,ho⟩ := undef_pure (.bits 64) trivial (nextLabel 6550 s) t
  obtain ⟨off,hf⟩ := undef_pure (.bits 64) trivial (nextLabel 6551 r) i
  obtain ⟨init,hi⟩ := undef_pure (.bits 128) trivial (nextLabel 6552 i) d
  let acc := Mem.accSVEV2 .MemOp_STORE false true true (Mem.adDraw d) d.regs
  let ss := lengthSites (streaming a.regs) a.regs
  let u := BtiStep.bumpsState ss a
  have ur : u.regs = d.regs := (BtiStep.bumpsState_regs ss a).trans ar
  have last := bumps_mem ss a
  have hq : SveByteWriteQ u 1 acc := by
    unfold acc
    rw [← ur]
    exact sveByteWriteQ_accSVEV2 u false true true _
  refine ⟨u,acc,ur.trans dr,last.1.trans (mu.1.trans (ms.1.trans sm)),
    last.2.trans (mu.2.trans (ms.2.trans se)),hq,?_⟩
  intro real _ pc
  rw [go real pc]
  have mask : pValue (pg fields) 16 t.regs = m := by
    change pValue (pg fields) 16 s.regs = m
    rw [sr,mask_value]
  unfold finish
  rw [Prog.run_choose,ho]
  change (readSized (pValue (pg fields) 16) (fun v => .choose 6551 (.bits 64)
    (fun j => .choose 6552 (.bits 128) (fun k => access fields v k orig j)))).run t = _
  rw [Bytes.readSized_run,mask,Prog.run_choose]
  simp only [i, r, ks] at hf
  rw [hf]
  change (Prog.choose 6552 (.bits 128) _).run i = _
  rw [Prog.run_choose,hi]
  change (access fields m init orig off).run d = _
  rw [access,Mem.accSVEProgV2_run]
  have hb : Bytes.base fields.rn a.regs = b := by
    rw [ar,dr]
    change ((CntbRegistry.start.regs.gpr.set 0 b)[0]?).getD 0 = b
    simp
  have hf' : offset fields.rm a.regs = b := hb
  have hz : zValue (zt fields) 128 a.regs = 0xab#128 := by
    rw [ar,dr]
    change zValue (zt fields) 128 (dispatched 1 2047).regs = _
    decide +kernel
  have active : Mask.anyActive m (width fields) = true := act
  simp only [selectBase,active,Bool.not_true,Bool.false_eq_true,ite_false]
  change (Prog.peek (Bytes.base fields.rn) (fun ptr => .peek (offset fields.rm) fun v =>
    readSized (zValue (zt fields) 128) (transfer fields m acc (ptr,v)))).run a = _
  rw [Prog.run_peek,hb,Prog.run_peek,hf',Bytes.readSized_run]
  change (transfer fields m acc (b,b) (zValue (zt fields) 128 a.regs)).run u = _
  rw [hz]
  rfl

end
end IsaWitness.Chip.GB10.St1bBrRegistry.Sparse
