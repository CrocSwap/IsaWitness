/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.ActiveSPSelect
import all IsaWitness.Chip.GB10.St1bBrSPReady
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.St1bBrSPGate
public import IsaWitness.Chip.GB10.St1bBrSPGate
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
namespace IsaWitness.Chip.GB10.St1bBrSP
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

theorem to_alignment (b : BitVec 64) :
    ∃ (u : State) (idle fetch : Prog), u.events = (start 1 b).events ∧ u.mem = (start 1 b).mem ∧
      u.regs = (dispatched 1 b).regs ∧ LdstKit.spBad u.regs = true ∧
      ∀ (real : Type) [SailReal real] (pc : Int),
        (__DecodeA64 (real := real) pc query.word : SailM Unit) (start 1 b) =
          (selectBase 31#5 true idle fetch).run u := by
  let m := 1#16
  obtain ⟨s,sr,sm,se,so,go⟩ := to_finish m b
  let t := bumpState 6550 s
  let ks := lengthSites (streaming t.regs) t.regs
  let r := BtiStep.bumpsState ks t
  let i := bumpState 6551 r
  let d := bumpState 6552 i
  let u := skipState (Mem.accVectorSites d.regs) (bumpState 769 d)
  have dr : d.regs = (dispatched m b).regs := (BtiStep.bumpsState_regs ks t).trans sr
  have ur : u.regs = d.regs := BtiStep.bumpsState_regs _ _
  have ms := bumps_mem ks t
  have mu := bumps_mem (Mem.accVectorSites d.regs) (bumpState 769 d)
  obtain ⟨orig,ho⟩ := undef_pure (.bits 64) trivial (nextLabel 6550 s) t
  obtain ⟨off,hf⟩ := undef_pure (.bits 64) trivial (nextLabel 6551 r) i
  obtain ⟨init,hi⟩ := undef_pure (.bits 128) trivial (nextLabel 6552 i) d
  let acc := Mem.accSVEV2 .MemOp_STORE false true true (Mem.adDraw d) d.regs
  let k := transfer (vl := 128) fields m acc
  refine ⟨u,k (orig,off) init,.peek (Bytes.base fields.rn) (fun ptr => .peek (offset fields.rm) fun v =>
    readSized (zValue (zt fields) 128) (k (ptr,v))),mu.2.trans (ms.2.trans se),
    mu.1.trans (ms.1.trans sm),ur.trans dr,?_,?_⟩
  · rw [ur,dr]
    exact (by decide +kernel : LdstKit.spBad (dispatched 1 0).regs = true)
  intro real _ pc
  refine (go real pc).trans ?_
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

  rw [show Mask.anyActive m (width fields) = true by unfold m; decide +kernel]
  rfl

end
end IsaWitness.Chip.GB10.St1bBrSP
