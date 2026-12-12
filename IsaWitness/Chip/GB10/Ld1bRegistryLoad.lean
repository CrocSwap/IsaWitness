/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bRegistryGate
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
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
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Ld1bBi
open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.SimdLength IsaWitness.Std.SimdAccess
open IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10.Ld1bRegistry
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
theorem decoded_to_load (m : BitVec 16) (b : BitVec 64) (act : Mask.anyActive m 8 = true) :
    ∃ (u : State) (acc : AccessDescriptor) (data : BitVec 8) (init : BitVec 128),
      u.regs = (dispatched m b).regs ∧ u.mem = (start m b).mem ∧
      u.events = (start m b).events ∧ SveByteReadQ u 1 acc ∧
      ∀ (real : Type) [SailReal real] (pc : Int),
        (__DecodeA64 (real := real) pc query.word : SailM Unit) (start m b) =
        (load m 0 16 (address 0 16 b) acc data init).run u := by
  obtain ⟨s,sr,sm,se,go⟩ := to_finish m b
  let t := bumpState 6140 s
  let ks := lengthSites (streaming t.regs) t.regs
  let r := BtiStep.bumpsState ks t
  let i := bumpState 6141 r
  let d := bumpState 6142 i
  let u := skipState (Mem.accVectorSites d.regs) (bumpState 769 d)
  have dr : d.regs = (dispatched m b).regs := (BtiStep.bumpsState_regs ks t).trans sr
  have ur : u.regs = d.regs := BtiStep.bumpsState_regs _ _
  have ms := bumps_mem ks t
  have mu := bumps_mem (Mem.accVectorSites d.regs) (bumpState 769 d)
  obtain ⟨orig,ho⟩ := undef_pure (.bits 64) trivial (nextLabel 6140 s) t
  obtain ⟨init,hi⟩ := undef_pure (.bits 128) trivial (nextLabel 6141 r) i
  obtain ⟨data,hd⟩ := undef_pure (.bits 8) trivial (nextLabel 6142 i) d
  let acc := Mem.accSVEV2 .MemOp_LOAD false true true (Mem.adDraw d) d.regs
  have hq : SveByteReadQ u 1 acc := by
    unfold acc
    rw [← ur]
    exact sveByteReadQ_accSVEV2 u false true true _
  refine ⟨u,acc,data,init,ur.trans dr,mu.1.trans (ms.1.trans sm),mu.2.trans (ms.2.trans se),hq,?_⟩
  intro real _ pc
  rw [go real pc]
  have mask : pValue (pg fields) 16 t.regs = m := by
    change pValue (pg fields) 16 s.regs = m
    rw [sr,mask_value]
  have hb : Bytes.base fields.rn u.regs = b := by
    rw [ur,dr]
    change ((CntbRegistry.start.regs.gpr.set 0 b)[0]?).getD 0 = b
    simp
  unfold finish
  rw [Prog.run_choose,ho]
  change (readSized (pValue (pg fields) 16) (fun v => .choose 6141 (.bits 128)
    (fun j => .choose 6142 (.bits 8) (fun k => access fields v j k orig)))).run t = _
  rw [Bytes.readSized_run,mask,Prog.run_choose]
  simp only [i, r, ks] at hi
  rw [hi]
  change (Prog.choose 6142 (.bits 8) _).run i = _
  rw [Prog.run_choose,hd]
  change (access fields m init data orig).run d = _
  rw [access,Mem.accSVEProgV2_run]
  simp only [selectBase,act,Bool.not_true,Bool.false_eq_true,ite_false]
  change (Prog.peek (Bytes.base fields.rn) (transfer fields m init data acc)).run u = _
  rw [Prog.run_peek,hb]
  rfl

end
end IsaWitness.Chip.GB10.Ld1bRegistry
