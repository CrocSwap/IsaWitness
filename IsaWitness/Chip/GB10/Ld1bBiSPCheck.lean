/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.Ld1bBiSPReady
public import IsaWitness.Chip.GB10.ActiveSPSelect
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.VheWitness
public import IsaWitness.Std.UserView.Leak.Internal.Leak.SveTracePrefix
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Ld1bBiProgram
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup
public import IsaWitness.Chip.GB10.Ld1bBiSPGate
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
namespace IsaWitness.Chip.GB10.Ld1bBiSP
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.Leak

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

public theorem to_alignment (b : BitVec 64) :
    ∃ (u : State) (idle fetch : Prog), u.events = (start 1 b).events ∧ u.mem = (start 1 b).mem ∧
      u.regs = (dispatched 1 b).regs ∧ LdstKit.spBad u.regs = true ∧
      ∀ (real : Type) [SailReal real] (pc : Int),
        (__DecodeA64 (real := real) pc query.word : SailM Unit) (start 1 b) =
          (selectBase 31#5 true idle fetch).run u := by
  let m := 1#16
  obtain ⟨s,sr,sm,se,so,go⟩ := to_finish m b
  let t := bumpState 6140 s
  let ks := lengthSites (streaming t.regs) t.regs
  let r := BtiStep.bumpsState ks t
  let i := bumpState 6141 r
  let d := bumpState 6142 i
  let u := skipState (Mem.accVectorSites d.regs) (bumpState 769 d)
  have ms := bumps_mem ks t
  have mu := bumps_mem (Mem.accVectorSites d.regs) (bumpState 769 d)
  obtain ⟨orig,ho⟩ := undef_pure (.bits 64) trivial (nextLabel 6140 s) t
  obtain ⟨init,hi⟩ := undef_pure (.bits 128) trivial (nextLabel 6141 r) i
  obtain ⟨data,hd⟩ := undef_pure (.bits 8) trivial (nextLabel 6142 i) d
  let acc := Mem.accSVEV2 .MemOp_LOAD false true false (Mem.adDraw d) d.regs
  let runLoad := transfer fields m init data acc
  have dr : d.regs = (dispatched m b).regs := (BtiStep.bumpsState_regs ks t).trans sr
  have ur : u.regs = d.regs := BtiStep.bumpsState_regs _ _
  refine ⟨u,runLoad orig,.peek (Bytes.base fields.rn) runLoad,mu.2.trans (ms.2.trans se),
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
  change (readSized (pValue (pg fields) 16) (fun v => .choose 6141 (.bits 128)
    (fun j => .choose 6142 (.bits 8) (fun k => access fields v j k orig)))).run t = _
  rw [Bytes.readSized_run,mask,Prog.run_choose]
  simp only [i, r, ks] at hi
  rw [hi]
  change (Prog.choose 6142 (.bits 8) _).run i = _
  rw [Prog.run_choose,hd]
  change (access fields m init data orig).run d = _
  rw [access,Mem.accSVEProgV2_run]
  rw [show Mask.anyActive m 8 = true by unfold m; decide +kernel]
  rfl

end IsaWitness.Chip.GB10.Ld1bBiSP
