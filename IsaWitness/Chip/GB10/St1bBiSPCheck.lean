/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Forms.Sve.Write.Predicate
public import IsaWitness.Std.UserView.Leak.Internal.Leak.SveTracePrefix
public import IsaWitness.Chip.GB10.ActiveSPSelect
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Chip.GB10.St1bBiSPReady
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.St1bBiProgram
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup
public import IsaWitness.Chip.GB10.St1bBiSPGate
import all IsaWitness.Std.Kit.EodCases

public import IsaWitness.Chip.GB10.Ld1bRegistryLoad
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
namespace IsaWitness.Chip.GB10.St1bBiSP
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000

public theorem to_alignment :
    ∃ (u : State) (idle fetch : Prog), u.events = (start 1 0).events ∧ u.mem = (start 1 0).mem ∧
      u.regs = (dispatched 1 0).regs ∧ LdstKit.spBad u.regs = true ∧
      ∀ bt : Bool, (BtiStep.decodePrefix 2148 [] (body bt fields)).run (start 1 0) =
          (selectBase 31#5 true idle fetch).run u := by
  obtain ⟨s,sr,sm,se,_,go⟩ := to_finish 1 0
  let t := bumpState 6698 s
  let ks := lengthSites (streaming t.regs) t.regs
  let r := BtiStep.bumpsState ks t
  let d := bumpState 6699 r
  have dr : d.regs = s.regs := BtiStep.bumpsState_regs ks t
  have ms := Ld1bRegistry.bumps_mem ks t
  obtain ⟨orig,ho⟩ := undef_pure (.bits 64) trivial (nextLabel 6698 s) t
  obtain ⟨init,hi⟩ := undef_pure (.bits 128) trivial (nextLabel 6699 r) d
  let u := skipState (Mem.accVectorSites d.regs) (bumpState 769 d)
  have ur : u.regs = d.regs := BtiStep.bumpsState_regs _ _
  have mu := Ld1bRegistry.bumps_mem (Mem.accVectorSites d.regs) (bumpState 769 d)
  let acc := Mem.accSVEV2 .MemOp_STORE false true false (Mem.adDraw d) d.regs
  let next := transfer (vl := 128) fields 1#16 acc
  refine ⟨u,next orig init,.peek (Bytes.base fields.rn) (fun ptr =>
    readSized (zValue (zt fields) 128) (next ptr)),mu.2.trans (ms.2.trans se),
    mu.1.trans (ms.1.trans sm),ur.trans (dr.trans sr),?_,?_⟩
  · rw [ur,dr,sr]; decide +kernel
  intro bt
  rw [go bt]
  have mask : pValue (pg fields) 16 t.regs = 1#16 := by
    change pValue (pg fields) 16 s.regs = _
    rw [sr]; decide +kernel
  unfold finish
  rw [Prog.run_choose,ho]
  change (readSized (pValue (pg fields) 16) (fun v => .choose 6699 (.bits 128)
    (fun j => access fields v j orig))).run t = _
  rw [Bytes.readSized_run,mask,Prog.run_choose]
  simp only [d, r, ks] at hi
  rw [hi]
  change (access fields 1#16 init orig).run d = _
  rw [access,Mem.accSVEProgV2_run]
  rw [show Mask.anyActive 1#16 (width fields) = true by decide +kernel]
  rfl

end IsaWitness.Chip.GB10.St1bBiSP
